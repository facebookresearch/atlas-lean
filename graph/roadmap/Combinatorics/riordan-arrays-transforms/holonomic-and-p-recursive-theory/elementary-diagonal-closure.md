# Lipshitz's theorem for elementary diagonals

Let $K$ be a field of characteristic zero, $m\ge 2$ and $F\in K[[x_1,\ldots,x_m]]$ D-finite over $K$. For every $1\le i<j\le m$, the elementary diagonal $\Delta_{i,j}F$ is D-finite over $K$ in the $m-1$ variables left after deleting $x_j$. In particular, when $m=2$ the result is a univariate D-finite series.

## Depends on

- [D-finiteness in several variables](multivariate-d-finiteness.md)
- [Elementary diagonal of a formal power series](elementary-diagonal.md)
- [Univariate D-finite formal power series](d-finite-formal-power-series.md)

## Proof depends on

- [One differential equation per variable](pure-derivative-equations.md)
- [An elementary diagonal as a formal residue](diagonal-as-formal-residue.md)
- [Coefficient rule for formal partial derivatives](../../../RingTheory/formal-power-series/partial-derivatives-of-multivariate-power-series/formal-partial-derivative/coefficient-of-a-first-partial.md) of the original series
- [Commutation with iterated partial derivatives](../../../RingTheory/formal-power-series/partial-derivatives-of-multivariate-power-series/pderiv-iterated-pderiv.md)
- Finite derivative span after the Laurent substitution and rational prefactor (see Expansion)
- [Differential elimination by dimension counting](differential-elimination.md)
- [A polynomial telescoper for a holonomic differential ideal](differential-telescoper.md)
- [A telescoper annihilates the formal residue](formal-residue-of-telescoper.md)

## Expansion

Before applying differential elimination, isolate the following proof obligation. Rename the chosen variables $x,y$ and write $\mathbf z$ for the remaining variables, possibly none. For D-finite $F$, establish that the mixed partial derivatives of

$$
H=s^{-1}F(s,t/s,\mathbf z)\in K((s))[[t,\mathbf z]],
$$

including $H$ itself, span a finite-dimensional space over $K(s,t,\mathbf z)$ in the fraction field of this ring. Account for differentiation in $s$, in $t$ and in each remaining variable, and for the factor $s^{-1}$. The residue formula alone does not supply this step.

## Sources

- J. Bell and D. Smertnig, [*D-finite multivariate series with arithmetic restrictions on their coefficients*](https://doi.org/10.4153/S0008414X22000517), *Canadian Journal of Mathematics* **75** (2023), 1745–1779, §1 on the coefficient field and §7, the diagonal convention and the first sentence of the proof of Lemma 7.1.
- S. Chen, M. Kauers and C. Koutschan, [*Creative Telescoping*](https://arxiv.org/pdf/2505.05345v1), Institut Henri Poincaré lecture notes, arXiv:2505.05345v1, §§1.11–1.12, pp. 53–57, for differential elimination and the bivariate residue argument.
- L. Lipshitz, [*D-finite power series*](https://doi.org/10.1016/0021-8693(89)90222-6), *Journal of Algebra* **122** (1989), 353–373, Proposition 2.5 and Theorem 2.7 (not read; unverified). Bell and Smertnig cite these for the closure of D-finite series under diagonals, in the proof of their Lemma 7.1.
