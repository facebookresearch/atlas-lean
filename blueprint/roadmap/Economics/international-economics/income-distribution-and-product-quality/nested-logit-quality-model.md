# Fajgelbaum–Grossman–Helpman model of income distribution and product quality

An economy has a continuum of individuals of mass $N$ who differ in their endowments of effective labor; a homogeneous good, produced competitively with one unit of effective labor per unit, is the numeraire and is always produced, so the wage per unit of effective labor is $1$ and an individual's income is $y$, with distribution function $G(y)$. Every individual can afford one unit of any differentiated variety at the prevailing prices.

- **Preferences.** There is a finite set $Q$ of quality levels; $J_q$ is the finite set of varieties of quality $q$. An individual $h$ who consumes $z$ units of the homogeneous good and one unit of variety $j \in J_q$ has utility $u_j^h = zq + \varepsilon_j^h$, where $\varepsilon_j^h$ is $h$'s idiosyncratic evaluation of $j$, and buys exactly one differentiated variety, the one maximizing $(y - p_j)q + \varepsilon_j^h$ at prices $p_j$.
- **Tastes.** The vectors $\varepsilon^h$ are distributed independently across individuals with the generalized extreme value distribution

    $$\exp\bigl[-\sum_{q \in Q}\bigl(\sum_{j \in J_q}e^{-\varepsilon_j/\theta_q}\bigr)^{\theta_q}\bigr],$$

    with $\theta_q \in (0, 1)$ for all $q$.

- **Assumption 1.** $\theta_q$ is increasing in $q$.
- **Demand.** By the nested-logit formulas (McFadden), the fraction of individuals with income $y$ who buy variety $j \in J_q$ is $\rho_j(y) = \rho_{j|q}\,\rho_q(y)$, where

    $$\rho_{j|q} = \frac{e^{-p_jq/\theta_q}}{\sum_{l \in J_q}e^{-p_lq/\theta_q}}, \qquad \rho_q(y) = \frac{\bigl[\sum_{j \in J_q}e^{(y - p_j)q/\theta_q}\bigr]^{\theta_q}}{\sum_{\omega \in Q}\bigl[\sum_{j \in J_\omega}e^{(y - p_j)\omega/\theta_\omega}\bigr]^{\theta_\omega}}.$$

- **Supply.** Firms enter freely at any quality level $q$ by employing $f_q$ units of effective labor to develop a variety, and use $c_q$ units of labor per unit of output. A firm producing variety $j$ of quality $q$ earns $\pi_j = d_j(p_j - c_q) - f_q$, where $d_j = N\,\mathbb E[\rho_j(y)]$ is its aggregate demand and $\mathbb E$ is the expectation over the income distribution. Firms set prices to maximize profits taking the aggregate sums in $\rho_{j|q}$ and $\rho_q$ as given, and entry at each quality level continues until profits are zero, with the number $n_q$ of producers of quality $q$ treated as a continuous variable.

## Depends on

No page: the statement is self-contained.

## Proof depends on

No page: a definition has no proof.

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section II (the homogeneous good, the income distribution, preferences (1), the GEV distribution, demand (2)–(4) and Assumption 1) and Section II.B (pricing and profits, free entry). Formulas read from rendered page images of the published (University of Chicago Press typeset, not JSTOR) copy. (Read in the published version.)
