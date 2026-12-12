# Konus intermediate reference utility theorem

Some reference bundle on the segment joining the two observed bundles yields a true cost-of-living index lying between the Paasche and Laspeyres indexes. This is why the two fixed-basket indexes jointly bracket a genuine economic index.

**Setting.** Let $u:\mathbb{R}^N_+\to\mathbb{R}$ be continuous and strongly monotone ($q\ge q'$, $q\ne q'$ implies $u(q)>u(q')$). For $t\in\{0,1\}$ let $p^t\in\mathbb{R}^N_{++}$, $w^t>0$ and let $q^t$ maximize $u$ on the budget set $\{q\ge 0: p^t\cdot q\le w^t\}$. For $\lambda\in[0,1]$ put $q^\lambda=(1-\lambda)q^0+\lambda q^1$.

**Theorem (Konüs 1939).** There is $\lambda\in[0,1]$ such that

$$
\min\{P_L,P_P\}\le P_K\left(p^0,p^1;u(q^\lambda)\right)\le \max\{P_L,P_P\}.
$$

**Proof idea.** Since $q^\lambda\ge 0$ is nonzero, strong monotonicity gives $u(q^\lambda)>u(0)$, so $e(u(q^\lambda),p^0)>0$. The expenditure function is continuous in utility for continuous locally nonsatiated preferences, so $g(\lambda)=P_K(p^0,p^1;u(q^\lambda))$ is continuous. By the Konüs bounds $g(0)\le P_L$ and $g(1)\ge P_P$; a case split on the order of $P_L,P_P$ and the intermediate value theorem give the claim.

## Depends on

- [Economic price and quantity indexes](economic-price-quantity-index.md)
- [Bilateral index number formulas](bilateral-index-formulas.md)
- [Konus bounds on the true cost-of-living index](konus-laspeyres-paasche-bounds.md)

## Proof depends on

- [Konus bounds on the true cost-of-living index](konus-laspeyres-paasche-bounds.md)
- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)
- [Monotonicity of the expenditure function](../../expenditure-function/monotonicity-of-the-expenditure-function.md)

## Sources

- [Konüs (1939), The Problem of the True Index of the Cost of Living, Econometrica 7, 10–29](https://doi.org/10.2307/1906997)
