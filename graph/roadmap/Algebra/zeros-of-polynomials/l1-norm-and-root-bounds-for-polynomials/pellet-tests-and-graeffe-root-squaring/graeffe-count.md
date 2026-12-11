# A successful Graeffe test counts roots in the original disk

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Write $\Delta=\{z\in\mathbb C:|z-m|<r\}$, with $m\in\mathbb C$ and $r>0$. Let $0\le k\le n$ be an integer. If the Graeffe coefficient comparison $T_k^G(\Delta,K,F)$ succeeds for some real $K\ge1$, then $F$ has exactly $k$ roots in $\Delta$, counted with multiplicity. Here the comparison is made on the unit disk after applying the prescribed Graeffe iterations to $F(m+rX)$. The soundness implication is for $K\ge1$, even though Algorithm 2 lists its input parameter in $[1,3/2]$.

## Depends on

- [Pellet’s test after shifting and squaring the roots](graeffe-test.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Moving the coefficient test to the unit disk](unit-disk-test.md)
- [The roots and leading coefficient after Graeffe iteration](roots-after-squaring.md)
- [A successful Pellet test counts roots with multiplicity](pellet-count.md)

## Expansion

One needs the multiplicity-preserving change of variables and preservation of the open unit-disk count under root squaring. The count to which Pellet’s theorem is applied is the one for the transformed polynomial.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A simple near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v3), arXiv:1509.06231v3 (published version: J. Symbolic Comput. 86, 51–96); §3.2, Lemma 3(b), p. 13, and its proof and Algorithm 2, p. 14. Equation (1), p. 4, gives the input normalization.
