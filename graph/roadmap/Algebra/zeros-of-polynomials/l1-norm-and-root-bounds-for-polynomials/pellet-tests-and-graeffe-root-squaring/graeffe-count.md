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

The shifted polynomial after squaring can have an unnormalized leading coefficient. Before applying the normalized criterion, multiply the iterate by a power of two that puts the absolute value of that coefficient in $(1/4,1]$. Both sides of the strict coefficient inequality acquire the same positive factor, and the roots and their multiplicities are unchanged. This uses the normalization remark after equation (1) in v4, p. 4.

One needs the multiplicity-preserving change of variables and preservation of the open unit-disk count under root squaring. The count to which Pellet’s theorem is applied is the one for the transformed polynomial.

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (8 November 2016), §3.2, Lemma 1(b), pp. 14–15, and Algorithm 2, p. 15; the scaling remark follows (1), p. 4. The coefficient comparison uses the root count stated in Theorem 1, p. 13.
- R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*, Journal of Symbolic Computation 86 (2018), 51–96 (not read; unverified)
- Q. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Clarendon Press, 2002, §9.2, cited through Becker et al., arXiv:1509.06231v4, Theorem 1 p. 13, for Pellet’s theorem (not read; unverified)
