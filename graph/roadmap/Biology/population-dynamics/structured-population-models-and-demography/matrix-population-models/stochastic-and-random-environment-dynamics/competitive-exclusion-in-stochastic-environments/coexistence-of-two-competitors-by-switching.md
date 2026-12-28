# Coexistence of two competitors by switching

Two species compete for one linearly consumed resource. The environment switches at random between two states, and in each state one species excludes the other. This page asks whether random switching between such environments can let both species persist.

Let $r(t)$ be a continuous-time Markov chain on $\{1, 2\}$. It switches from environment 1 to environment 2 at rate $q_{12}$, and from environment 2 to environment 1 at rate $q_{21}$. Two species with densities $x = (x_1, x_2)$ compete for one resource with linear consumption, so that in environment $u = r(t)$

$$\frac{dx_i}{dt} = x_i\Big(-\alpha_i(u) + b_i(u)\big(\bar R(u) - a_1(u) x_1 - a_2(u) x_2\big)\Big).$$

Here $\alpha_i(u) \ge 0$ is the death rate of species $i$ in environment $u$ in the absence of the resource. $b_i(u)$ is the efficiency of species $i$ in using the resource. $\bar R(u)$ is the maximal resource in environment $u$. $a_i(u) \ge 0$ is the amount of resource that a unit density of species $i$ uses up. The environment $E_u$ is this system with $r(t) = u$ held fixed. It is a competitive Lotka-Volterra system in which one species excludes the other. Species $i$ wins in $E_u$ when, in $E_u$, species $i$ persists and the other species goes extinct. The pair $(x(t), r(t))$ is a piecewise deterministic Markov process.

For each species $i$, let $\mu_i$ be the invariant probability measure of the switched process $(x_i(t), r(t))$ on $(0, \infty) \times \{1, 2\}$ when the other species $k$ is absent. The invasion rate of species $k$ is the average of its per-capita growth rate at low density against this stationary distribution: $\Lambda_{x_k} = \sum_{u=1}^2 \int_0^\infty \big(-\alpha_k(u) + b_k(u)(\bar R(u) - a_i(u) y)\big)\, \mu_i(dy, u)$. The empirical occupation measure at time $t$ gives each set $A$ the fraction $t^{-1}\int_0^t \mathbf 1\{(x(s), r(s)) \in A\}\,ds$ of the time in $[0, t]$ that the process spends in $A$. Here $\mathbf 1\{\cdot\}$ is the indicator. The topological support of a measure is the smallest closed set of full mass.

**Theorem.** There exist environments $E_1, E_2$ with the same maximal resource $\bar R(1) = \bar R(2)$, such that either species 1 wins in both, or species 1 wins in $E_1$ and species 2 wins in $E_2$, together with rates $q_{12}, q_{21} > 0$ for which both invasion rates of the switched system are positive. Consequently the joint process $(x(t), r(t))$ has a unique invariant probability measure $\Pi$ on $[0, \infty)^2 \times \{1, 2\}$ giving full mass to $(0, \infty)^2 \times \{1, 2\}$, and from every initial state in $(0, \infty)^2 \times \{1, 2\}$ the empirical occupation measures of $(x(t), r(t))$ converge weakly to $\Pi$ almost surely. The population marginal of $\Pi$ is concentrated on a compact set and gives full mass to $(0, \infty)^2$. In particular, with probability one the two species coexist, and competitive exclusion fails.

*Note.* Theorem 5.2 (Section 5) states that the invariant measure is supported on a compact subset of the positive orthant; as printed this is false, and the page states only that it gives full mass to $(0, \infty)^2$.

## Remarks

The source's claims beyond the statement above. Spending time in both environments produces a rescue effect that forces both species to persist, even when the same species wins in both fixed environments (Section 5, after Theorem 5.2).

## Sources

- A. Hening and D. H. Nguyen, The competitive exclusion principle in stochastic environments, *J. Math. Biol.* 80 (2020), 1323–1351, <https://doi.org/10.1007/s00285-019-01464-y>; preprint arXiv:1810.00954. Section 5, Theorem 5.2 and the discussion after it (preprint numbering).
- M. Benaïm and C. Lobry, Lotka–Volterra with randomly fluctuating environments or "How switching between beneficial environments can make survival harder", *Ann. Appl. Probab.* 26 (2016), 3754–3785, <https://doi.org/10.1214/16-AAP1192>.
