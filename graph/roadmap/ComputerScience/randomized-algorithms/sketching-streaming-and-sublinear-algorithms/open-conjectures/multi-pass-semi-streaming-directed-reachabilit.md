# Multi-Pass Semi-Streaming Directed s-t Reachability

Does there exist a semi-streaming algorithm that decides directed $s$-$t$ reachability in $n$-vertex digraphs with $n(\log n)^{O(1)}$ bits of memory and $n^{1/2-\Omega(1)}$ passes, or even $O(\log n)$ passes, over an adversarially ordered edge stream?

The input is a digraph $G=(V,E)$ with vertex set $V=\{1,\dots,n\}$ and two vertices $s,t\in V$, all known before the stream starts. The stream lists every arc of $E$ exactly once, in an order chosen by an adversary. A $p$-pass algorithm reads that same sequence $p$ times, keeps at most $S$ bits of memory between consecutive arcs, and at the end outputs whether $G$ contains a directed path from $s$ to $t$. A randomized algorithm must answer correctly with probability at least $2/3$ on every input and every arc order. For $S=S(n)$ let

$$
P_S(n)=\min\{\,p:\ \text{some } p\text{-pass algorithm with memory } S(n) \text{ decides } s\text{-}t \text{ reachability on all } n\text{-vertex inputs}\,\}.
$$

The question asks for the growth of $P_S(n)$ in the semi-streaming regime $S(n)=n(\log n)^{C}$ for a constant $C$:

- Is $P_S(n)\le n^{1/2-\delta}$ for some constant $\delta>0$, and in particular is $P_S(n)=(\log n)^{O(1)}$ or $O(\log n)$?
- Or does every semi-streaming algorithm need $n^{\Omega(1)}$ passes, for instance $n^{1/2-o(1)}$?

Undirected $s$-$t$ connectivity is excluded: it is solved in one pass in this model ([semi-streaming connectivity via a spanning forest](../semi-streaming-matching-and-vertex-cover/semi-streaming-spanning-forest-connectivity.md)).

## What would settle it

A semi-streaming algorithm with $n^{1/2-\delta}$ passes for some $\delta>0$ would improve the best known upper bound polynomially; one with $(\log n)^{O(1)}$ passes would nearly match the known lower bound. In the other direction, a proof that every algorithm with $n(\log n)^{O(1)}$ bits needs $n^{\Omega(1)}$ passes would settle the exponential gap, and a proof of $n^{1/2-o(1)}$ passes would show that the known algorithms are essentially optimal.

## Status

As of 2026-12-12, Chen, Kol, Paramonov, Saxena, Song and Yu, and Ghosh and Janfaza, pose the pass complexity of semi-streaming directed reachability as open in the versions cited; this page does not certify its present status. In those versions the best known bounds are $\Omega(\log n/\log\log n)$ passes and $n^{1/2+o(1)}$ passes, an exponential gap. Chen et al. prove that every $o(\sqrt{\log n})$-pass algorithm needs $n^{2-o(1)}$ bits of space, so such algorithms must essentially store the graph. Ghosh and Janfaza give $n^{1/2+o(1)}$-pass semi-streaming algorithms for topological sorting, acyclicity testing and strongly connected components, matching the reachability upper bound.

## Depends on

- [Semi-streaming graph model with insertion-only, dynamic and random-order edge streams](../semi-streaming-matching-and-vertex-cover/semi-streaming-graph-model.md)

## Proof depends on

None.

## Sources

- L. Chen, G. Kol, D. Paramonov, R. R. Saxena, Z. Song and H. Yu, "Almost optimal super-constant-pass streaming lower bounds for reachability", SIAM Journal on Computing, special issue for STOC 2021, [https://doi.org/10.1137/21M1417740](https://doi.org/10.1137/21M1417740); preprint ECCC TR21-027, [https://eccc.weizmann.ac.il/report/2021/027](https://eccc.weizmann.ac.il/report/2021/027).
- P. Ghosh and A. Janfaza, "Square-root pass semi-streaming algorithms for digraph problems", preprint, arXiv:2611.03594v1 (2026), [https://arxiv.org/abs/2611.03594v1](https://arxiv.org/abs/2611.03594v1), abstract.
- V. Guruswami and K. Onak, "Superlinear lower bounds for multipass graph processing", Proceedings of the 28th IEEE Conference on Computational Complexity (CCC 2013).
