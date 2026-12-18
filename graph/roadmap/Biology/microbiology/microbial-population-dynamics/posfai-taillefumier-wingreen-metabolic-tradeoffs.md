# Posfai-Taillefumier-Wingreen metabolic trade-offs and unlimited coexistence

If each species allocates a fixed enzyme budget among substitutable nutrients, any number of species can coexist at an equal-uptake steady state when the normalized supply lies in the relative interior of the convex hull of their strategies.

Let $m$ species compete for $p$ substitutable nutrients supplied at rates $s_i > 0$; species $\sigma$ has strategy $\alpha_\sigma \in \mathbb{R}^p_+$ with $\sum_i\alpha_{\sigma i} = E > 0$, and $\dot n_\sigma = n_\sigma\bigl(v\sum_i\alpha_{\sigma i}r_i(c_i) - \delta\bigr)$, $\dot c_i = s_i - \sum_\sigma n_\sigma\alpha_{\sigma i}r_i(c_i)$, with nutrient value $v > 0$, death rate $\delta > 0$ and continuous increasing uptake functions $r_i$ with $r_i(0) = 0$. Let $\hat s = Es/\sum_is_i$ and $r^* = \delta/(vE)$, and assume $r^* < \sup_cr_i(c)$ for every $i$, so $r_i(c_i^*) = r^*$ has a unique solution $c_i^*$. An equal-uptake steady state is one with $r_i(c_i) = r^*$ for all $i$.

**Theorem (Posfai, Taillefumier and Wingreen, 2017).** There is an equal-uptake steady state with all $n_\sigma > 0$ if and only if $\hat s$ lies in the relative interior of $\operatorname{conv}\{\alpha_1, \dots, \alpha_m\}$ (its interior relative to the affine hull of the strategies). In that case $c = c^*$ and the positive steady-state abundances are exactly the strictly positive solutions of

$$
\sum_{\sigma=1}^mn_\sigma\alpha_\sigma = \frac{s}{r^*},
$$

a single point when the $\alpha_\sigma$ are affinely independent; in general they form the relative interior of the polytope of nonnegative solutions. Thus arbitrarily many species can coexist, beyond the competitive exclusion bound of $p$ species. Steady states without equal uptake can exist for other supplies (for example with identical strategies and linear uptake), so the hull condition characterizes only the equal-uptake branch.

## Depends on

None.

## Proof depends on

- [Brouwer's fixed-point theorem](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point-of-finite.md)
- [LaSalle's invariance principle](../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Consumer–resource model with enzyme-budget metabolic strategies.
2. Equal-uptake steady states: the equation r_i(c_i) = r* and the convex-combination representation of the normalized supply.
3. Relative-interior characterization, the structure of the set of positive abundances, and the role of the budget constraint.

## Sources

- [A. Posfai, T. Taillefumier and N. S. Wingreen, *Metabolic trade-offs promote diversity in a model ecosystem*, Phys. Rev. Lett. 118 (2017), 028103](https://doi.org/10.1103/PhysRevLett.118.028103)
