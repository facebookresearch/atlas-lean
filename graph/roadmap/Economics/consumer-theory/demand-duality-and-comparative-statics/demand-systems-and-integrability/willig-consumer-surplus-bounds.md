# Willig's consumer surplus bounds

When the income elasticity of demand for a good stays in a known range, the compensating and equivalent variations of a change in its price are bracketed by explicit functions of the Marshallian surplus, income and the elasticity bounds.

**Setting.** Only the price of good 1 changes, from $p^0$ to $p^1$ with $0<p^1<p^0$, other prices fixed and suppressed; income is $m>0$. Demand $x_1(t,y)>0$ is $C^1$ and utility-generated with expenditure function $e$. Let $u^0,u^1$ be utilities at $(p^0,m)$ and $(p^1,m)$, and define

$$
A=\int_{p^1}^{p^0}x_1(t,m)\,dt,\qquad C=m-e(p^1,u^0),\qquad E=e(p^0,u^1)-m .
$$

Assume the income elasticity $\eta=(y/x_1)\,\partial x_1/\partial y$ satisfies $\eta_L\le\eta(t,y)\le\eta_U$ for $t\in[p^1,p^0]$ and $y$ in an open interval containing $[m-C,m+E]$. For a constant $\eta$ put $a=A/m$ and

$$
C(\eta)=m-m\bigl(1-(1-\eta)a\bigr)^{1/(1-\eta)},\qquad E(\eta)=m\bigl(1+(1-\eta)a\bigr)^{1/(1-\eta)}-m,
$$

with the limits $C(1)=m(1-e^{-a})$ and $E(1)=m(e^{a}-1)$, whenever the bases are positive.

**Theorem (Willig 1976).**

$$
C(\eta_U)\le C\le C(\eta_L),\qquad E(\eta_L)\le E\le E(\eta_U).
$$

For constant $\eta$ this gives $(A-C)/A=\eta A/(2m)+O(a^2)$ and $(E-A)/A=\eta A/(2m)+O(a^2)$ as $a\to0$.

## Depends on

- [Compensating variation of a price change](../../compensating-variation/compensating-variation.md)
- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)
- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Roy's identity](../../duality-of-expenditure-and-indirect-utility/roy-s-identity.md)
- [Expenditure at the indirect utility level equals wealth](../../duality-of-expenditure-and-indirect-utility/expenditure-indirect-utility-eq.md)

## Expansion

- Along the indifference curve, $\mu(t)=e(t,u^0)$ solves $\mu'(t)=x_1(t,\mu(t))$ with $\mu(p^0)=m$, by Shephard's lemma and duality.
- For constant elasticity the ODE separates: $\mu^{1-\eta}$ changes linearly in $\int x_1(t,m)\,dt$, giving $C(\eta)$ and $E(\eta)$.
- The elasticity bounds give $x_1(t,y)$ between $x_1(t,m)(y/m)^{\eta_L}$ and $x_1(t,m)(y/m)^{\eta_U}$; an ODE comparison argument yields the brackets.
- Expand the closed forms in a to obtain the first-order error rule.

## Sources

- Willig (1976), Consumer's surplus without apology, American Economic Review 66.
- Exact surplus methods: [Nonparametric estimation of exact consumer surplus and deadweight loss, in Econometrics and Economic Theory in the 20th Century, Cambridge University Press](https://doi.org/10.1017/ccol0521633230.004)
