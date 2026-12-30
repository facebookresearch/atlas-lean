# Optimal residence times when some patches are not worth entering

Let $k\ge1$, let $p_1,\dots,p_k>0$ and $\tau>0$, and let $g_1,\dots,g_k$ be [gain functions](is-gain-family.md) that are continuous at $0$: each $g_i$ is nondecreasing and concave on $[0,\infty)$ and differentiable on $(0,\infty)$, and $g_i(0)=0$. Let $E^*$ be the supremum of the [intake rate](intake-rate.md)

$$
E(t_1,\dots,t_k)=\frac{\sum_ip_i\,g_i(t_i)}{\tau+\sum_ip_i\,t_i}\qquad(t_1,\dots,t_k\ge0),
$$

and call an allocation $(t_i)$ *optimal* if $E(t_1,\dots,t_k)=E^*$. For each $i$ let $m_i=\lim_{t\downarrow0}g_i(t)/t=\sup_{t>0}g_i(t)/t\in[0,\infty]$ and $b_i=\lim_{t\to\infty}g_i(t)/t\in[0,\infty)$. Suppose that $E^*>b_i$ for every $i$.

1. There is an optimal allocation, and $(t_i)$ is optimal if and only if for every $i$ either $t_i>0$ and $g_i'(t_i)=E^*$, or $t_i=0$ and $m_i\le E^*$.
2. In every optimal allocation $t_i=0$ if $m_i<E^*$, and $t_i>0$ if $m_i>E^*$. If $g_i$ is strictly concave on $[0,\infty)$, then $t_i$ is the same in all optimal allocations.

So a patch type is worth entering only if its initial rate of gain $m_i$ is at least the best long-run rate. The supposition cannot be dropped in 1: if $E^*=b_i$ for some $i$, there may be no optimal allocation, for instance for $k=1$ and $g_1(t)=t$.

## Depends on

- [Gain functions](is-gain-family.md)
- [Long-run intake rate](intake-rate.md)

## Proof depends on

- [The best long-run intake rate as the least solution of an inequality](best-intake-rate-as-a-least-solution.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Stationary points of convex functions are global minimizers](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-of-has-fderiv-at-eq-zero.md)
- The derivative vanishes at an interior local maximum (`IsLocalMax.deriv_eq_zero` in Mathlib).
- A strictly concave function has at most one maximizer on a convex set (`StrictConcaveOn.eq_of_isMaxOn` in Mathlib).

## Expansion

First find the place of the rule in E. L. Charnov, *Theoretical Population Biology* 9 (1976), 129–136, and that of the tangent construction in Chapter 3 of D. W. Stephens and J. R. Krebs, *Foraging Theory* (1986). Then compare the statement with the treatment of patch types that are not exploited in the article cited below.

## Related topics

- [The marginal value theorem, necessity](deriv-eq-intake-rate-of-is-max-on.md) and [sufficiency](is-max-on-of-deriv-eq.md): the case in which all residence times are positive.
- [Marginal value theorem and the sensitivity of optimal residence times](../../../lotka-volterra-predator-prey-model/marginal-value-theorem-of-optimal-foraging/marginal-value-theorem-and-the-sensitivity-of-optimal-residence-times.md): how the optimum changes with the quality of the patches.

## Sources

- V. Calcagno, L. Mailleret, É. Wajnberg and F. Grognard, *How optimal foragers should respond to habitat changes: a reanalysis of the Marginal Value Theorem*, *Journal of Mathematical Biology* 69 (2014), <https://doi.org/10.1007/s00285-013-0734-y>, section "The Marginal Value Theorem", Eqs. 1–5, for optima in which some patch types are not exploited (not read; unverified). The form given here and its proof are derived here.
