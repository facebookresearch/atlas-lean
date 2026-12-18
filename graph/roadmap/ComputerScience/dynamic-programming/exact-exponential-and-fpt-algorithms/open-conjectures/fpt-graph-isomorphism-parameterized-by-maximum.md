# Fixed-parameter tractable isomorphism testing parameterized by maximum degree

Can isomorphism of two $n$-vertex graphs of maximum degree at most $d$ be decided in time $f(d) \cdot n^{O(1)}$ for some computable function $f$? The best known algorithms run in time $n^{O((\log d)^c)}$ for an absolute constant $c$.

The input is a pair of finite simple undirected graphs $G_1, G_2$, each with $n$ vertices and maximum degree at most $d$. They are isomorphic if some bijection $\pi : V(G_1) \to V(G_2)$ satisfies $\{u, v\} \in E(G_1) \Leftrightarrow \{\pi(u), \pi(v)\} \in E(G_2)$. The question asks whether there are a computable function $f$, a constant $c_0$ and an algorithm that decides whether $G_1 \cong G_2$ in time

$$
f(d) \cdot n^{c_0}
$$

for all $n$ and $d$, that is, whether graph isomorphism parameterized by maximum degree is [fixed-parameter tractable](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md).

## What would settle it

An algorithm with running time $f(d)\, n^{O(1)}$ would answer the question positively. A negative answer would need evidence such as W[1]-hardness of isomorphism parameterized by maximum degree, which would be surprising given that the problem is not known to be NP-hard.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Luks gave an $n^{O(d)}$ algorithm, improved by Babai, Kantor and Luks to $n^{O(d/\log d)}$; Grohe, Neuen and Schweitzer give time $n^{O((\log d)^c)}$, which generalizes [Babai's quasi-polynomial algorithm](../../../../TheoryOfComputation/fine-grained-complexity/graph-isomorphism-in-quasipolynomial-time/conjecture-holds.md). The survey of Grohe and Neuen discusses whether this can be improved to fixed-parameter tractability.

## Depends on

- [Directed graph isomorphism as a decision problem](../../../../TheoryOfComputation/randomized-and-quantum-complexity/graph-isomorphism-and-arthur-merlin-proofs/graph-iso-dec.md)
- [Fixed-parameter tractable problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md)

## Proof depends on

None.

## Sources

- M. Grohe, D. Neuen, P. Schweitzer, "A Faster Isomorphism Test for Graphs of Small Degree", FOCS 2018; SIAM Journal on Computing 52(6) (2023), arXiv:1802.04659v2.
- M. Grohe, D. Neuen, "Recent advances on the graph isomorphism problem", Surveys in Combinatorics 2021, arXiv:2011.01366v2.
