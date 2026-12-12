# Monopolistic competition trade model with variable markups and a choke price

There are countries $i = 1, \dots, n$ with populations $L_i$ and wages $w_i$, one factor (labor, mobile across goods and immobile across countries) and a continuum of differentiated goods $\omega \in \Omega$.

- **Demand.** All consumers have the same preferences and income $y$. Facing prices $p = (p_\omega)$, a consumer demands $q_\omega(p, y) = Q(p, y) \, D\bigl(p_\omega/P(p, y)\bigr)$ of good $\omega$, where $D$ is strictly decreasing and the aggregate shifters $Q$ and $P$ solve

    $$\int_\Omega \bigl[H(p_\omega/P)\bigr]^{\beta} \bigl[p_\omega Q D(p_\omega/P)\bigr]^{1-\beta} d\omega = y^{1-\beta}, \qquad Q^{1-\beta} \Bigl[\int_\Omega p_\omega Q D(p_\omega/P) \, d\omega\Bigr]^{\beta} = y^{\beta},$$

    with $\beta \in \{0, 1\}$ and $H$ strictly increasing and strictly concave. ($\beta = 0$ covers additively separable utility, $\beta = 1$ QMOR expenditure functions and Kimball preferences.)

- **A1 (choke price).** $D(x) = 0$ for all $x \ge 1$ (the choke price normalized to $1$, so that $P$ is the choke price).
- **Firms.** Monopolistic competition with either restricted entry (an exogenous measure $\bar N_i$ of firms in country $i$) or free entry (firms hire $F_i > 0$ units of labor to enter, and aggregate profits net of entry costs $w_i F_i$ are zero). A firm of country $i$ with productivity $z$ delivers a unit to country $j$ at constant cost $w_i \tau_{ij}/z$, with iceberg costs $\tau_{ij} \ge 1$ and $\tau_{ii} = 1$; there are no fixed costs of market access, markets are segmented and parallel trade is prohibited, so each firm charges its monopoly price in each market.
- **A2 (Pareto).** Productivities are drawn independently across firms from $G_i(z) = 1 - (b_i/z)^{\theta}$ for $z \ge b_i$, with a common $\theta > 0$.
- **Markups.** With $\varepsilon_D(x) = -\, d\ln D(x)/d\ln x$ for $0 < x < 1$, a firm of relative efficiency $v = P/c$ (with $c$ its marginal cost) sells in the market only if $c \le P$, that is $v \ge 1$. It charges the markup $m = \mu(v)$, assumed to be the unique solution of $m = \varepsilon_D(m/v)/(\varepsilon_D(m/v) - 1)$ for every $v > 1$, and $\mu(1) = 1$. The *average markup elasticity* is the constant

    $$\rho = \int_1^\infty \frac{d\ln\mu(v)}{d\ln v} \, \frac{(\mu(v)/v) D(\mu(v)/v) v^{-\theta-1}}{\int_1^\infty (\mu(v')/v') D(\mu(v')/v') v'^{-\theta-1} \, dv'} \, dv.$$

$\lambda_{jj}$ denotes the share of country $j$'s expenditure on domestic goods, and a *small trade shock* is a change of trade costs from $\tau$ to $\tau + d\tau$.

## Remarks

The source, Section 3.1.1, after equation (5): "We assume that for any $v>0$, there exists a unique $m\equiv\mu(v)$ that solves equation (5)."

## Depends on

No page: the statement is self-contained.

## Proof depends on

No page: a definition has no proof.

## Sources

- C. Arkolakis, A. Costinot, D. Donaldson and A. Rodríguez-Clare, "The elusive pro-competitive effects of trade", *Review of Economic Studies* 86(1):46–80, 2019, <https://doi.org/10.1093/restud/rdx075>: Section 2 (demand system (1)–(3), Assumption A1, firms and entry, Assumption A2), Section 3.1 (markup equation (5) and the uniqueness assumption), Section 4 (small changes in trade costs) and equation (20) (the markup elasticity $\rho$). (Read in the published version.)
