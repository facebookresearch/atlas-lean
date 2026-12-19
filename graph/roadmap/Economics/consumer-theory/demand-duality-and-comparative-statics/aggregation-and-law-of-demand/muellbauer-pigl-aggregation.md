# Muellbauer PIGL/PIGLOG exact aggregation

Aggregate budget shares coincide with the shares of a single representative income that does not depend on prices, for every income distribution, exactly when the common cost function is of price-independent generalized linear (PIGL) or logarithmic (PIGLOG) form.

**Setting.** All households share a utility-generated $C^2$ demand system with budget shares $w_i(p,m)$, $p\in\mathbb{R}^n_{++}$, $m>0$, and cost function $c(u,p)$. For incomes $m^1,\dots,m^H>0$, aggregate shares are $W_i=\sum_hm^hw_i(p,m^h)/\sum_hm^h$. Representative income holds if there is $m_0=m_0(m^1,\dots,m^H)$, independent of $p$, with $W_i=w_i(p,m_0)$ for all $i$, $p$ and all income vectors and $H\ge2$.

**Theorem (Muellbauer 1975, 1976).** Representative income holds if and only if, for functions $a,b$ concave and homogeneous of degree one in $p$, either

$$
c(u,p)=\bigl((1-u)\,a(p)^{\alpha}+u\,b(p)^{\alpha}\bigr)^{1/\alpha}\quad(\alpha\ne0),\qquad\text{or}\qquad\log c(u,p)=(1-u)\log a(p)+u\log b(p).
$$

The shares are then $w_i=A_i(p)+B_i(p)\,m^{-\alpha}$ (PIGL) or $w_i=A_i(p)+B_i(p)\log m$ (PIGLOG), and the representative income is

$$
m_0^{-\alpha}=\frac{\sum_h(m^h)^{1-\alpha}}{\sum_hm^h}\qquad\text{or}\qquad\log m_0=\frac{\sum_hm^h\log m^h}{\sum_hm^h}.
$$

## Depends on

- [Rank of a demand system](demand-system-rank.md)
- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)
- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)

## Expansion

- Sufficiency: substitute the share forms and verify the stated representative income directly.
- Necessity: representative income for all distributions forces each share to be affine in a single price-independent income transform, hence of rank at most two.
- Solve the resulting functional equation for the transform, obtaining powers or the logarithm, and integrate to the stated cost functions.

## Sources

- [Muellbauer (1975), Aggregation, income distribution and consumer demand, Review of Economic Studies 42](https://doi.org/10.2307/2296792)
- Muellbauer (1976), Community preferences and the representative consumer, Econometrica 44.
