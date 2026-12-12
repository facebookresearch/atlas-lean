# Exponential form of the finite-subset product

Let $(c_n)_{n\ge1}$ be a sequence of natural numbers with $c_n=0$ for all but finitely many $n$, and let $F(t)=\sum_{n\ge1}c_nt^n$. In the ring $\mathbb Q[[t]]$ of formal power series,

$$\prod_{n\ge1}(1+t^n)^{c_n}=\exp\!\left(\sum_{k\ge1}\frac{(-1)^{k-1}}{k}F(t^k)\right).$$

Here $\exp(w)=\sum_{m\ge0}w^m/m!$ is the formal exponential of a series $w$ with constant coefficient zero, and the series in the exponent has constant coefficient zero because $F$ has no constant term. The product has finitely many factors different from $1$.

## Depends on

- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on

- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md)
- [Formal exponential turns sums into products](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-add.md)
- [Multivariate exponential as substitution into exp](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-eq-subst.md), which identifies the exponential here with Mathlib's `PowerSeries.exp`, so that $\exp(\log(1+u))=1+u$ applies

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, proof, "Powerset construction", p. 29, equation (23) (the exponential–logarithm transformation $A(z)=\exp(\log A(z))$, the expansion $\log(1+u)=u-u^2/2+u^3/3-\cdots$ and the exchange of the order of summation)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`PowerSeries.subst_exp_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L135) (`exp` and `log` are mutually inverse: substituting `log` into `exp` gives `1 + X`).
