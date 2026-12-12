# Bonnisseau-Cornet existence of marginal cost pricing equilibria

Bonnisseau and Cornet proved that an economy with several nonconvex firms, each pricing at marginal cost in the Clarke normal cone sense, has a marginal cost pricing equilibrium under bounded losses and a survival condition.

**Setting.** Use the economy and notation of the marginal cost pricing companion definition, with $X_i=\mathbb{R}^{\ell}_{+}$ and preferences complete, transitive, continuous, convex and strictly monotone. Let $\phi_j(y_j)=N_{Y_j}(y_j)\cap\Delta$ for $y_j\in\partial Y_j$. The production equilibria are

$$
PE=\Big\{(p,y)\in\Delta\times\prod_j\partial Y_j:\ p\in\textstyle\bigcap_j\phi_j(y_j),\ \omega+\sum_j y_j\ge 0\Big\}.
$$

**Theorem (Bonnisseau and Cornet 1990).** Assume:

- the set of attainable productions $\{y\in\prod_j Y_j:\omega+\sum_j y_j\ge 0\}$ is bounded;
- (bounded losses) there is $\alpha\in\mathbb{R}$ with $p\cdot y_j\ge-\alpha$ for all $j$, all $y_j\in\partial Y_j$ and all $p\in\phi_j(y_j)$;
- (feasibility and survival) $0\in Y_j$ for every $j$ and $\omega\gg0$. At every profile with $p\in\bigcap_j\phi_j(y_j)$, impose $p\cdot(\omega+\sum_j y_j)>0$ and $r_i(p,y)>0$ for every $i$, not just at profiles already known to be attainable.

Then a marginal cost pricing equilibrium exists.

## Depends on

[Marginal cost pricing equilibrium](marginal-cost-pricing-equilibrium.md)

## Proof depends on

None.

## Expansion

- Parametrize the boundaries $\partial Y_j$ homeomorphically by a simplex-type set, using free disposal (each $\partial Y_j$ is Lipschitz-homeomorphic to a hyperplane).
- Build a correspondence on prices and boundary points combining demands and the normal-cone pricing rule; the Clarke normal cone has closed graph and convex values.
- Apply Kakutani's theorem to a truncated problem, then use bounded losses and survival to keep incomes positive and remove the truncation.

## Sources

- [Bonnisseau and Cornet (1990), Existence of Marginal Cost Pricing Equilibria in Economies with Several Nonconvex Firms, Econometrica 58, 661-682](https://doi.org/10.2307/2938195)
