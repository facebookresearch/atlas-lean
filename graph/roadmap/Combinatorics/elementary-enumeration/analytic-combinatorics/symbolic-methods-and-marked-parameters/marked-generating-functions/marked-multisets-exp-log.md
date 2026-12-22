# Exp–log form of the marked multiset product

Fix a finite number $d\ge1$ of marks. Let $(X,w)$ be a combinatorial class with no size-zero objects and marks $\xi:X\to\mathbb N^d$. Write $R=\mathbb Q[u_1,\ldots,u_d]$, $W_x=t^{w(x)}\boldsymbol u^{\xi(x)}$, and let $H=\sum_{x\in X}W_x\in R[[t]]$ be the ordinary marked series of $X$. Then in $R[[t]]$,

$$\prod_{x\in X}(1-W_x)^{-1}=\exp\!\left(\sum_{r\ge1}\frac{H_r}{r}\right).$$

Here $H_r=H(t^r,u_1^r,\ldots,u_d^r)=\sum_{x\in X}W_x^r$ substitutes the $r$th power for each variable. Both the product and the sum are formal in $R[[t]]$. At each degree only finitely many objects and integers $r$ contribute. Consequently, the ordinary marked series of finite multisets of members of $X$, including the empty multiset and with sizes and marks added with multiplicity, is the series on the right.

## Depends on

- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Multiset construction for unlabelled classes](../ordinary-symbolic-method/multiset-construction.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on

- [Weighted Euler product for multisets](marked-multiset-euler-product.md)
- [Coefficient of the exponential in a given degree](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/coeff-exp-of-constant-coeff-zero-degree.md)
- [Formal exponential turns sums into products](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-add.md)
- [Multivariate exponential as substitution into exp](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero-eq-subst.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1 (size hypothesis on p. 27), Eq. (25) and its exp–log derivation, pp. 29–30; marked extension in Theorem III.1 and its proof, pp. 165–166; formal exp–log identities in Appendix A.5, pp. 730–731](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`PowerSeries.coeff_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L48-L61) and [`PowerSeries.subst_exp_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L134-L144).
