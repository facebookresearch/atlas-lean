# Konus bounds on the true cost-of-living index

For a utility-maximizing consumer, the true cost-of-living index at base-period utility never exceeds the Laspeyres index, and the index at comparison-period utility is never below the Paasche index. Fixed-basket indexes therefore bound the economic index from opposite sides.

**Setting.** Let $u:\mathbb{R}^N_+\to\mathbb{R}$ be continuous and locally nonsatiated, with expenditure function $e$. For $t\in\{0,1\}$ let $p^t\in\mathbb{R}^N_{++}$, $w^t>0$, and let $q^t$ maximize $u$ on $\{q\in\mathbb{R}^N_+: p^t\cdot q\le w^t\}$, with $u^t=u(q^t)$. Let $P_L,P_P$ be the Laspeyres and Paasche indexes of $(p^0,p^1,q^0,q^1)$ and $P_K$ the Konüs index.

**Theorem (Konüs 1939).** The denominators $e(u^0,p^0)$ and $e(u^1,p^0)$ are strictly positive, and

$$
P_K(p^0,p^1;u^0)\le P_L,\qquad P_K(p^0,p^1;u^1)\ge P_P.
$$

**Proof idea.** Local nonsatiation gives $p^t\cdot q^t=w^t$ and $e(u^t,p^t)=p^t\cdot q^t>0$. Feasibility of $q^0$ at level $u^0$ gives $e(u^0,p^1)\le p^1\cdot q^0$, and feasibility of $q^1$ gives $e(u^1,p^0)\le p^0\cdot q^1$; if $e(u^1,p^0)=0$ then $u(0)\ge u^1$ and $e(u^1,p^1)=0$, a contradiction.

## Depends on

- [Economic price and quantity indexes](economic-price-quantity-index.md)
- [Bilateral index number formulas](bilateral-index-formulas.md)
- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)
- [Local nonsatiation on a consumption set](../../local-nonsatiation-and-budget-exhaustion/locally-nonsatiated.md)

## Proof depends on

- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)
- [Demand under locally nonsatiated utility exhausts the budget](../../local-nonsatiation-and-budget-exhaustion/dot-product-eq-of-is-marshallian-demand.md)
- [Expenditure at the indirect utility level equals wealth](../../duality-of-expenditure-and-indirect-utility/expenditure-indirect-utility-eq.md)

## Sources

- [Konüs (1939), The Problem of the True Index of the Cost of Living, Econometrica 7, 10–29](https://doi.org/10.2307/1906997)
