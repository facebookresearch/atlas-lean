# Existence with bounded-losses pricing rules

Bonnisseau and Cornet showed that equilibria exist when nonconvex firms follow general pricing rules, such as marginal or average cost pricing, provided the rules are upper hemicontinuous, convex-valued and entail bounded losses.

**Setting.** Use the economy of the marginal cost pricing companion definition with $X_i=\mathbb{R}^{\ell}_{+}$ and continuous, convex, strictly monotone complete preorders. Each firm $j$ follows a pricing rule $\varphi_j:\partial Y_j\rightrightarrows\Delta$. An equilibrium with pricing rules is $(x^*,y^*,p^*)$ with $y_j^*\in\partial Y_j$, $p^*\in\bigcap_j\varphi_j(y_j^*)$, consumers maximizing on $\{x:p^*\cdot x\le r_i(p^*,y^*)\}$, and

$$
\sum_i x_i^*=\omega+\sum_j y_j^* .
$$

**Theorem (Bonnisseau and Cornet 1988).** Assume:

- each $\varphi_j$ has closed graph and nonempty convex values;
- the attainable production set is bounded;
- (bounded losses) there is $\alpha\in\mathbb{R}$ with $p\cdot y_j\ge-\alpha$ whenever $y_j\in\partial Y_j$ and $p\in\varphi_j(y_j)$;
- (feasibility and survival) $0\in Y_j$ for every $j$ and $\omega\gg0$. At every profile with $p\in\bigcap_j\varphi_j(y_j)$, impose $p\cdot(\omega+\sum_j y_j)>0$ and $r_i(p,y)>0$ for all $i$.

Then an equilibrium with pricing rules exists.

Examples are marginal cost pricing $\varphi_j=N_{Y_j}\cap\Delta$, average cost pricing $\varphi_j(y_j)=\{p\in\Delta:p\cdot y_j=0\}$ where nonempty, and profit maximization for convex $Y_j$.

## Depends on

[Marginal cost pricing equilibrium](marginal-cost-pricing-equilibrium.md)

## Proof depends on

None.

## Expansion

- Use free disposal to map each $\partial Y_j$ homeomorphically onto a hyperplane, turning the boundary constraint into a parameter in a compact convex set after truncation.
- Define a correspondence on (prices, production parameters) whose fixed points equate the price with a point of every $\varphi_j$ and clear markets at consumer demands.
- Apply Kakutani's theorem and use bounded losses with survival to guarantee positive incomes and nonbinding truncations.

## Sources

- [Bonnisseau and Cornet (1988), Existence of equilibria when firms follow bounded losses pricing rules, Journal of Mathematical Economics 17, 119-147](https://doi.org/10.1016/0304-4068(88)90003-1)
