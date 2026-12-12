# Ordinary generating function of a marked class

Fix a finite number $d\ge1$ of marks. Work in $R[[t]]$, where $R=\mathbb Q[u_1,\ldots,u_d]$. Write $\boldsymbol u^{\boldsymbol m}=\prod_{j=1}^d u_j^{m_j}$. For the counting array $c_{n,\boldsymbol m}$ of $(X,w,\xi)$, the ordinary marked series is $H(t,\boldsymbol u)=\sum_{n\ge0}t^n P_n(\boldsymbol u)$ with

$$P_n=[t^n]H=\sum_{\boldsymbol m\in\mathbb N^d}c_{n,\boldsymbol m}\boldsymbol u^{\boldsymbol m}=\sum_{x\in X_n}\boldsymbol u^{\xi(x)}.$$

Both sums for $P_n$ are finite. Equivalently $H=\sum_{x\in X}t^{w(x)}\boldsymbol u^{\xi(x)}$, with the sum interpreted separately in each size degree.

For any $F\in R[[t]]$ and $r\ge1$, use $F_r$ as notation for `PowerSeries.expand` by $r$ followed by `PowerSeries.map` using the coefficient endomorphism `MvPolynomial.expand` by $r$. In coefficients, $[t^n]F_r$ is $P(\boldsymbol u^{[r]})$ for $P=[t^{n/r}]F$ if $r\mid n$, and zero otherwise, where $\boldsymbol u^{[r]}=(u_1^r,\ldots,u_d^r)$. Thus $a t^n\boldsymbol u^{\boldsymbol m}$ goes to $a t^{rn}\boldsymbol u^{r\boldsymbol m}$. This is a substitution, not the operation $F\mapsto F^r$.

The constructor rules using this notation cover general ordinary inheritance (Theorem III.1), not the separate simplified cumulative formulas for component counts in [§III.3.3, Proposition III.5 and Fig. III.7, pp. 170–171](https://ac.cs.princeton.edu/home/AC.pdf).

## Depends on

- [Counting array for a parameter vector](marked-counting-array.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Eq. (15), p. 163, and Definition III.4, Eq. (16) (ordinary case), p. 164](https://ac.cs.princeton.edu/home/AC.pdf); see also [Eqs. (17), (19)–(20) and Theorem III.1, pp. 164–166](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`PowerSeries.expand`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Expand.lean#L28-L36) and [`coeff_expand`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Expand.lean#L110-L115), [`PowerSeries.map` and `coeff_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L465-L477), and [`MvPolynomial.expand` and `expand_monomial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Expand.lean#L34-L55).
