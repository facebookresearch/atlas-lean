# Cremer-Pestieau-Rochet commodity taxes with multidimensional types

If households differ in an unobserved endowment as well as productivity, uniform commodity taxation alongside the optimal income tax is no longer optimal: taxing goods that the better-endowed mimicker buys more of relaxes the binding incentive constraint.

**Setting.** Extend the two-type self-selection economy: type $h$ has wage $w_h$ and an unobservable non-labor endowment $e_h\ge0$, with $e_2>e_1$. Preferences $u(g(x),y/w)$ are weakly separable with a common subutility $g$ over goods $x\in\mathbb R^m_{\ge0}$; for consumer prices $q$ and spending $s$, demands $x(q,s)$ are differentiable. The government observes pre-tax labor income $y$ and offers bundles $(B_h,y_h)$ of disposable labor income; type $h$ spends $B_h+e_h$. Consider an optimum of the problem with nonlinear income taxation and no commodity taxes, $q=\mathbf 1$, at which the constraint of type $2$ not to choose $(B_1,y_1)$ binds with multiplier $\gamma>0$, the other incentive constraint is slack and the multiplier on revenue is positive.

**Theorem (Cremer, Pestieau and Rochet 2001).** Introduce a small tax $dt_k$ on good $k$ and raise each $B_h$ by $x_k(\mathbf 1,B_h+e_h)\,dt_k$. To first order every type keeps its utility, revenue is unchanged, and the slack of the binding constraint rises by

$$
\lambda_2\big[x_k(\mathbf 1,B_1+e_2)-x_k(\mathbf 1,B_1+e_1)\big]\,dt_k ,
$$

where $\lambda_2>0$ is the marginal utility of spending of type $2$ at the mimicking bundle. Hence if some good $k$ has $x_k$ strictly increasing in spending, the allocation without commodity taxes is not optimal: at a regular optimum a small positive tax on that good, with the bundles $(B_h,y_h)$ chosen anew, improves welfare. The compensated change alone has no first-order effect on welfare.

## Expansion

- Verify that the compensation keeps each type on its own indifference curve by the envelope theorem.
- Compute first-order revenue: the tax collects $\sum_h\pi_hx_k(\cdot)dt_k$, exactly offset by the compensations.
- Compute the change in the mimicker utility at the low-type bundle and sign it by normality.
- Use the positive multiplier to turn the relaxed constraint into a strict welfare gain.

## Depends on

- [Two-type self-selection optimal tax economy](two-type-self-selection-tax-economy.md)

## Proof depends on

- [Two-type self-selection optimal tax economy](two-type-self-selection-tax-economy.md)

## Sources

- Cremer, Pestieau and Rochet (2001), Direct versus indirect taxation: the design of the tax structure revisited, International Economic Review: [doi:10.1111/1468-2354.00133](https://doi.org/10.1111/1468-2354.00133)
