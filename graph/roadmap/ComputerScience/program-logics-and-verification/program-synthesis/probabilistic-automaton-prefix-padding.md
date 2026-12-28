# Deterministic prefix padding of a probabilistic automaton

Let $\mathcal B$ be a probabilistic finite automaton with strict cut-point $p\in[0,1)$ over a finite alphabet $\Sigma$ with at least two symbols, and let $N$ be a positive integer. By adding a deterministic prefix-reading stage, one can effectively construct a probabilistic finite automaton $\mathcal B'$ over the same alphabet with the same cut-point, and $N$ distinct nonempty words $u_1,\ldots,u_N$ over $\Sigma$, no one of which is a prefix of another, such that

$$
L(\mathcal B')=\bigcup_{j=1}^N\{u_jw:w\in L(\mathcal B)\},
$$

where $u_jw$ denotes concatenation. In particular, $L(\mathcal B')$ contains at least $N$ distinct words exactly when $L(\mathcal B)$ is nonempty.

## Depends on

- [Probabilistic automata and cut-point languages](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

None.

## Sources

- Daniel J. Fremont, Alexandre Donzé, Sanjit A. Seshia, and David Wessel, Control Improvisation, FSTTCS 2015, LIPIcs 45 (2015), doi:10.4230/LIPIcs.FSTTCS.2015.463; arXiv:1411.0698v5, Appendix A, proof of Theorem 5.3, first paragraph.
