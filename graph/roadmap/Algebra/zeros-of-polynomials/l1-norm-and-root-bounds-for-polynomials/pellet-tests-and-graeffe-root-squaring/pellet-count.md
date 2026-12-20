# A successful Pellet test counts roots with multiplicity

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Write $\Delta=\{z\in\mathbb C:|z-m|<r\}$, with $m\in\mathbb C$ and $r>0$. If $T_k(\Delta,K,F)$ holds for an integer $0\le k\le n$ and a real $K\ge1$, then the total multiplicity of the roots of $F$ in $\Delta$ is $k$. The disk is open. This is an implication from success, not a claim that the comparison succeeds on every disk with $k$ roots.

## Depends on

- [The strict coefficient test on a disk](coefficient-test.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Proof depends on

- [Moving the coefficient test to the unit disk](unit-disk-test.md)
- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [L1 norm as a sum up to the degree](../l1-norm-eq-sum-range.md)

## Expansion

The missing step is the strict boundary comparison between the selected monomial and the sum of the remaining terms on the unit circle. Rouché’s theorem on a disc gives the relevant zero-count comparison.

## Related results

- [Root bound by the L1 norm](../aeval-lt-l1-norm-of-monic-of-aeval-eq-ze.md)

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (8 November 2016), Theorem 1, p. 13, with the input convention (1), p. 4. The manuscript invokes Pellet’s theorem for the count; it does not supply its proof there.
- R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*, Journal of Symbolic Computation 86 (2018), 51–96 (not read; unverified)
- Q. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Clarendon Press, 2002, §9.2, cited through Becker et al., arXiv:1509.06231v4, Theorem 1 p. 13, for Pellet’s theorem (not read; unverified)
