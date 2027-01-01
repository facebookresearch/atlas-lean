# Diamond many-person Ramsey tax rule

With heterogeneous households, optimal commodity taxes cut compensated demand for each good in proportion to one minus its distributional characteristic, so by a smaller proportion for goods bought mainly by households with high social value of income. Their tax rates need not be lower, since these also depend on the Slutsky responses.

**Setting.** Households $h=1,\dots,H$ have fixed lump-sum incomes $m^h$, smooth Marshallian demands $x^h(q,m^h)$ and indirect utilities $v^h(q,m^h)$ with $\partial v^h/\partial m>0$. Producer prices $p$ are fixed and consumer prices are $q=p+t$ for taxed goods $i=1,\dots,N$. Social welfare $W(v^1,\dots,v^H)$ is differentiable and increasing. The government maximizes $W$ subject to

$$
\sum_{h}\sum_{k}t_kx^h_k(q,m^h)=R .
$$

Write $X_i=\sum_hx^h_i$, $S^h_{ik}$ for the Slutsky terms of household $h$, $\beta^h=(\partial W/\partial v^h)(\partial v^h/\partial m)$ and, for a multiplier $\lambda>0$ on the revenue constraint, the net social marginal value of income

$$
b^h=\frac{\beta^h}{\lambda}+\sum_kt_k\frac{\partial x^h_k}{\partial m}.
$$

**Theorem (Diamond 1975).** At an interior optimum where the Lagrange conditions hold with $\lambda>0$ and $X_i>0$, for every taxed good $i$

$$
-\frac{\sum_h\sum_kt_kS^h_{ik}}{X_i}=1-r_i,\qquad r_i=\sum_h\frac{x^h_i}{X_i}\,b^h .
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Diamond (1975), A many-person Ramsey tax rule, Journal of Public Economics: [doi:10.1016/0047-2727(75)90009-2](https://doi.org/10.1016/0047-2727(75)90009-2)
