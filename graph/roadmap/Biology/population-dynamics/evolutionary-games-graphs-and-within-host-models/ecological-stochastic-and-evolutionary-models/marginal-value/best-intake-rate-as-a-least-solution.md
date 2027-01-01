# The best long-run intake rate as the least solution of an inequality

Let $k\ge1$, let $p_1,\dots,p_k>0$ and $\tau>0$, and let $g_1,\dots,g_k:[0,\infty)\to\mathbb R$ be nondecreasing and concave with $g_i(0)=0$. The [gain functions](is-gain-family.md) of the marginal value theorem are a special case; they are also differentiable on $(0,\infty)$, which is not needed here. Let $E^*$ be the supremum of the [intake rate](intake-rate.md)

$$
E(t_1,\dots,t_k)=\frac{\sum_ip_i\,g_i(t_i)}{\tau+\sum_ip_i\,t_i}\qquad(t_1,\dots,t_k\ge0).
$$

For $e\ge0$ put

$$
H(e)=\sum_ip_i\,\sup_{t\ge0}\bigl(g_i(t)-e\,t\bigr)\in[0,\infty].
$$

Each quotient $g_i(t)/t$ is nonincreasing in $t>0$. Let $b_i=\lim_{t\to\infty}g_i(t)/t\in[0,\infty)$ and $\beta=\max_ib_i$.

1. $E^*<\infty$, and $E^*$ is the smallest $e\ge0$ with $H(e)\le e\,\tau$.
2. $\beta\le E^*$. If $\beta=0$ and some $g_i$ is not identically $0$, then $E^*>\beta$.
3. If $E^*>\beta$, then $H(E^*)=E^*\tau$.

## Depends on

- [Long-run intake rate](intake-rate.md)

## Proof depends on

- An antitone function that is bounded below tends to its infimum at infinity (`tendsto_atTop_ciInf` in Mathlib), for the limits $b_i$

The rest of the proof compares the numerator with $e$ times the denominator, patch type by patch type.

## Expansion

Compare the statement with the article by Dinkelbach cited below, and look for its use in the literature on foraging.

## Related topics

- [Optimal residence times when some patches are not worth entering](optimal-residence-times-with-unused-patches.md): the allocations with the rate $E^*$.

## Sources

- W. Dinkelbach, *On nonlinear fractional programming*, Management Science 13(7) (1967), 492–498, doi:[10.1287/mnsc.13.7.492](https://doi.org/10.1287/mnsc.13.7.492): background, for replacing the maximum of a quotient by the sign of a difference.
- The statement and its proof are derived here.
