# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Oboudi’s Question 1 on degree sequences and strict independence-polynomial order

## Original statement

    For every positive integer $n$, let $T_1$ and $T_2$ be arbitrary finite simple trees of order $n$. Write $D_{T_i}$ for the degree sequence of $T_i$, arranged in nonincreasing order. Does
    $$D_{T_1}\succ D_{T_2}\quad\Longrightarrow\quad T_1\succ T_2$$
    hold for every such pair, with both strict comparisons defined below?

## Source or original work

    Mohammad Reza Oboudi, On the largest real root of independence polynomials of graphs, an ordering on graphs, and starlike trees, arXiv:1303.3222v1 (13 March 2013), DOI 10.48550/arXiv.1303.3222. §6, Question 1, printed p. 15 (PDF p. 15), immediately after Corollary 4 and the definition of the degree sequence D_G.

## Definitions and assumptions

    For a graph $G$ of order $n$, its degree sequence is $D_G=(d_1,\ldots,d_n)$, where $d_1\ge\cdots\ge d_n$ lists all vertex degrees with multiplicity. For two such sequences $D_G=(d_1,\ldots,d_n)$ and $D_H=(e_1,\ldots,e_n)$, Oboudi's strict lexicographic comparison $D_G\succ D_H$ means that there is a $j\in\{1,\ldots,n\}$ with $d_j>e_j$ and $d_i=e_i$ for every $i<j$.
    
    For a nonempty finite simple graph $G$, let $I(G,x)=\sum_{r=0}^{n}s_r(G)x^r$, where $s_r(G)$ counts independent vertex sets of size $r$, including the empty set for $r=0$. Let $\xi(G)$ be its greatest real root, which exists for such graphs. Oboudi's strict order on graphs is
    $$G\succ H\quad\Longleftrightarrow\quad I(G,x)\ne I(H,x)\ \text{as polynomials and}\ I(G,x)\le I(H,x)\ \text{for every }x\in[\xi(G),0].$$
    The left endpoint is determined by the first graph. Trees are connected and acyclic, and their maximum degrees may differ.
