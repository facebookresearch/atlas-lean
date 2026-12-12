# Pandora sequential search problem

In Pandora's problem a searcher faces finitely many closed boxes with independent random prizes and known opening costs, opens boxes one at a time, and may stop at any time to collect the best prize found so far, maximizing expected prize minus total opening cost.

**Setting.** Boxes $i=1,\dots,n$ carry independent prizes $X_i\sim F_i$ with $\mathbb{E}|X_i|<\infty$ and opening costs $c_i\ge 0$. A fallback value $x_0\in\mathbb{R}$ is available without search. Recall is free.

**Definition (Pandora problem).** A policy chooses, after each observation, either to stop or to open one unopened box, using only prizes already observed. If $S$ is the random set of boxes opened when the policy stops, its value is

$$
\mathbb{E}\Big[\max\Big(x_0,\max_{i\in S}X_i\Big)-\sum_{i\in S}c_i\Big],
$$

with $\max_{i\in\emptyset}X_i=-\infty$. The problem is to maximize this value over all policies.

**Definition (Reservation index).** For $c_i>0$, the reservation index $\sigma_i$ is the unique real solution of

$$
\mathbb{E}\big[(X_i-\sigma_i)^+\big]=c_i .
$$

For $c_i=0$ set $\sigma_i=\operatorname{ess\,sup}X_i\in(-\infty,\infty]$.

**Well-posedness.** The map $g(\sigma)=\mathbb{E}[(X_i-\sigma)^+]$ is continuous and nonincreasing, satisfies $g(\sigma)\ge\mathbb{E}X_i-\sigma\to\infty$ as $\sigma\to-\infty$ and $g(\sigma)\to 0$ as $\sigma\to\infty$, and is strictly decreasing on $\{\sigma<\operatorname{ess\,sup}X_i\}$ while vanishing beyond it; hence $\sigma_i$ exists and is unique when $c_i>0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Martin L. Weitzman, Optimal search for the best alternative, Econometrica 47(3) (1979), 641-654: [doi:10.2307/1910412](https://doi.org/10.2307/1910412)
