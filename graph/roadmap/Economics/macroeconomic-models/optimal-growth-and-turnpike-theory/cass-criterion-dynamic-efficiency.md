# Cass's criterion for dynamic efficiency

Work in the [one-sector neoclassical growth model](one-sector-neoclassical-growth-model.md), where $f$ is twice continuously differentiable with $f(0) = 0$, $f' > 0$ and $f'' < 0$, and let $(k_t, c_t)_{t \ge 0}$ be a feasible path whose capital stocks stay in a compact interval of $(0, \infty)$: there are $0 < \underline k \le \bar k < \infty$ with $\underline k \le k_t \le \bar k$ for every $t$. Then the path is inefficient if and only if

$$
\sum_{t=0}^{\infty} \prod_{s=1}^{t} f'(k_s) < \infty .
$$

Equivalently, with the present-value prices $p_t = \prod_{s=1}^{t} f'(k_s)^{-1}$ that support the path, the path is efficient if and only if $\sum_{t} 1 / p_t = \infty$. In particular, when $k_{\mathrm{g}}$ exists, a path with $k_t \ge k_{\mathrm{g}} + \varepsilon$ for some $\varepsilon > 0$ and all large $t$ is inefficient, since then $f'(k_t)$ stays below a constant smaller than $1$. This is the complete characterization of Cass (1972) of the capital paths that waste resources by accumulating too much capital; paths that stay above the golden rule are the leading example.

## Depends on

- [One-sector neoclassical growth model](one-sector-neoclassical-growth-model.md)

## Expansion

1. **Sufficiency of summability for inefficiency.** If the sum converges, construct a perturbed path that lowers capital at every date by amounts $\delta_t$ chosen so that the gain in consumption at date $0$ is not offset later: take $\delta_t$ proportional to $\prod_{s=1}^{t} f'(k_s)$ and use the strict concavity of $f$ and the bounds on $k_t$ to control the second-order error, keeping $c_t' \ge c_t$ at every date.
2. **Necessity.** If another feasible path dominates, compare the two paths using the support prices $p_t$, and use concavity of $f$ to show that the dominating path's consumption gains force the sum of the reciprocals $1 / p_t$ to converge.
3. **Golden rule corollary.** When $k_{\mathrm{g}}$ exists and $k_t \ge k_{\mathrm{g}} + \varepsilon$, strict concavity gives $f'(k_t) \le f'(k_{\mathrm{g}} + \varepsilon) < 1$, so the terms of the sum decay geometrically.

## Sources

- David Cass, "On capital overaccumulation in the aggregative, neoclassical model of economic growth: A complete characterization", *Journal of Economic Theory* 4(2):200–223, 1972, [doi:10.1016/0022-0531(72)90149-4](https://doi.org/10.1016/0022-0531(72)90149-4); Section IV, Theorem 3.
