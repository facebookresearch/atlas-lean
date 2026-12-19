# Exponential form of a finite Euler product

Let $c_1,\ldots,c_N$ be nonnegative integers, with $N\ge1$, and let $F(t)=\sum_{n=1}^Nc_nt^n$. In $\mathbb Q[[t]]$,

$$\prod_{n=1}^N(1-t^n)^{-c_n}=\exp\!\Bigl(\sum_{n=1}^Nc_n\sum_{k\ge1}\frac{t^{nk}}{k}\Bigr)=\exp\!\Bigl(\sum_{r\ge1}\frac{F(t^r)}{r}\Bigr).$$

The series $\sum_{k\ge1}t^{nk}/k$ is the formal logarithm of $(1-t^n)^{-1}$, the first equality is the exp--log relation applied to each factor together with the rule that the exponential turns sums into products, and the second is the exchange of the two summations: the series $\sum_{r\ge1}F(t^r)/r$ converges coefficientwise, since $F(t^r)$ has no term of degree below $r$.

## Depends on

- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on

- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md)
- [Multivariate exponential as substitution into exp](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-eq-subst.md)
- [Formal exponential turns sums into products](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-add.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009 (read in the authors' PDF dated 2008-10-03): [Theorem I.1, proof, "Multiset construction", Eq. (25), pp. 29–30 (the exp--log transformation and the exponential form $\exp(B(z)/1+B(z^2)/2+B(z^3)/3+\cdots)$)](https://ac.cs.princeton.edu/home/AC.pdf); [Appendix A.5, p. 731 (logarithm and exponential of formal power series are inverses of one another)](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`PowerSeries.coeff_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L55-L57) and [`PowerSeries.subst_exp_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L134-L144).
