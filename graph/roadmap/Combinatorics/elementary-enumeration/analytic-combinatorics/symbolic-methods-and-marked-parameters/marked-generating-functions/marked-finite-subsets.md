# Ordinary marked series of finite subsets

Let $H\in R[[t]]$, with $R=\mathbb Q[u_1,\ldots,u_d]$, be the ordinary marked series of a class with no size-zero objects. Give a finite subset the sum of its members' sizes and the coordinatewise sum of their marks. Its ordinary marked series, including the empty subset, is

$$\exp\!\left(\sum_{r\ge1}\frac{(-1)^{r-1}}{r}H_r\right).$$

Here $H_r$ uses the simultaneous size-and-mark power notation of the ordinary marked series. The exponential is formal in $R[[t]]$.

## Depends on

- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Finite-subset construction for unlabelled classes](../ordinary-symbolic-method/powerset-construction.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on


- [Weighted Euler product for finite subsets](marked-finite-subset-euler-product.md)
- [Formal exponential turns sums into products](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-add.md)
- [Multivariate exponential as substitution into exp](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-eq-subst.md)
- [Degree cutoff for marked finite subsets](marked-subset-degree-cutoff.md)
- [Exp–log conversion of a finite marked subset product](finite-marked-product-exp-log.md)
- [Coefficient of the exponential in a given degree](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/coeff-exp-of-constant-coeff-zero-degree.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem III.1, pp. 165–166](https://ac.cs.princeton.edu/home/AC.pdf); see also [Theorem I.1 (size hypothesis on p. 27), Eqs. (21)–(23), pp. 28–29, and Appendix A.5, pp. 730–731](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`PowerSeries.coeff_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L48-L61) and [`PowerSeries.subst_exp_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L134-L144).
