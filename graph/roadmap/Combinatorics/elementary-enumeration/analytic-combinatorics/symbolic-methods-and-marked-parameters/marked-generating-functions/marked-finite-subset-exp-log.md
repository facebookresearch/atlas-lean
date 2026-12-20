# Exponential form of a finite marked subset product

Let $(X,w)$ be a finite combinatorial class with no size-zero objects and marks $\xi:X\to\mathbb N^d$. Write $R=\mathbb Q[u_1,\ldots,u_d]$, put $W_x=t^{w(x)}\boldsymbol u^{\xi(x)}$, and let

$$H=\sum_{x\in X}W_x\in R[[t]].$$

For $r\ge1$, let $H_r$ be the simultaneous size-and-mark substitution from the ordinary marked series, so that $H_r=\sum_{x\in X}W_x^r$. Then

$$\prod_{x\in X}(1+W_x)=\exp\!\left(\sum_{r\ge1}\frac{(-1)^{r-1}}{r}H_r\right).$$

The sum and exponential are formal in $R[[t]]$. Since every $W_x$ has positive $t$-degree, each coefficient on the right involves only finitely many values of $r$.

## Depends on

- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on

- [Formal exponential turns sums into products](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-add.md)
- [Multivariate exponential as substitution into exp](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-eq-subst.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, proof of the powerset rule, Eqs. (22)–(23), pp. 28–29; marked extension in Theorem III.1 and its proof, pp. 165–166](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`PowerSeries.coeff_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L48-L61) and [`PowerSeries.subst_exp_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L134-L144).
