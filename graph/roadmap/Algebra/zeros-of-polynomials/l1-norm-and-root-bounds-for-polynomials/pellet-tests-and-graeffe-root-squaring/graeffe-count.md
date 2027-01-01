# A successful Graeffe test counts roots in the original disk

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Write $\Delta=\{z\in\mathbb C:|z-m|<r\}$, with $m\in\mathbb C$ and $r>0$. Let $0\le k\le n$ be an integer. If the Graeffe coefficient comparison $T_k^G(\Delta,K,F)$ succeeds for some real $K\ge1$, then $F$ has exactly $k$ roots in $\Delta$, counted with multiplicity. Here the comparison is made on the unit disk after applying the prescribed Graeffe iterations to $F(m+rX)$. The soundness implication is for $K\ge1$, even though Algorithm 2 lists its input parameter in $[1,3/2]$.

## Depends on

- [Pellet’s test after shifting and squaring the roots](graeffe-test.md), for the iteration count and the final coefficient comparison
- [Substitution of one univariate polynomial into another](../../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md), for the affine change of variable
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md), for the total root multiplicity of a split polynomial
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md), for the open disks

## Proof depends on

- [Natural degree is multiplicative under polynomial composition](../../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/degree.md), for the degree after the affine change of variable
- [Moving the coefficient test to the unit disk](unit-disk-test.md), for the coefficient form of the unit-disk test
- [The roots and leading coefficient after Graeffe iteration](roots-after-squaring.md), for the root multiset and leading coefficient of the iterate
- [A successful Pellet test counts roots with multiplicity](pellet-count.md), for the open-disk root count of a normalized polynomial

## Expansion

- The multiplicity-preserving correspondence between roots of $F$ in $\Delta$ and roots of $F(m+rX)$ in the open unit disk
- Invariance of the open unit-disk count under repeated squaring of the roots, including multiplicities when images coincide
- Normalization of a nonzero leading coefficient to modulus in $(1/4,1]$ by an integer power of two
- Invariance of the degree, root multiset and strict coefficient comparison under multiplication by a nonzero scalar

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (8 November 2016), §3.2, Lemma 1(b), pp. 14–15, and Algorithm 2, p. 15; the scaling remark follows (1), p. 4. The coefficient comparison uses the root count stated in Theorem 1, p. 13.
- R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*, Journal of Symbolic Computation 86 (2018), 51–96 (not read; unverified)
- Q. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Clarendon Press, 2002, §9.2, cited through Becker et al., arXiv:1509.06231v4, Theorem 1 p. 13, for Pellet’s theorem (not read; unverified)
