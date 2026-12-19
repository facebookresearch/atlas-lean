# Welfare rises and then falls as discrimination increases

In [monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md), with interval
$J$, demands $q_k$, profit functions $\pi_k$, consumer surpluses $CS_k$, convexities $\alpha_k$ of direct demand,
[curvatures of inverse demand](curvature-of-inverse-demand.md) $\sigma_k$, discriminatory prices $p_1^* \ne p_2^*$, weak
market $w$, strong market $s$ and uniform price $\bar p$, suppose that each $q_k$ is integrable on $[x, \infty)$ for every
$x \in J$, that the [increasing ratio condition](increasing-ratio-condition.md) holds, and that the welfare-to-curvature
ratios $z_w$ and $z_s$ are continuous on $J$ (which holds, for example, when each $q_k''$ is continuous). If

1. direct demand in the weak market is more convex than in the strong market at the uniform price,
   $\alpha_w(\bar p) > \alpha_s(\bar p)$, and
2. inverse demand in the strong market is at least as convex as in the weak market at the discriminatory prices,
   $\sigma_s(p_s^*) \ge \sigma_w(p_w^*)$,

then along the [price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md), extended by
$p_w(r^*) = p_w^*$ with $r^* = p_s^* - p_w^*$, there is $\hat r \in (0, r^*)$ such that welfare $W(r)$ is strictly
increasing on $[0, \hat r]$ and strictly decreasing on $[\hat r, r^*]$, with $W'(r) > 0$ for $r \in (0, \hat r)$ and
$W'(r) < 0$ for $r \in (\hat r, r^*)$.

**The ratio difference is strictly decreasing.** Put $g(r) = z_w(p_w(r)) - z_s(p_s(r))$ on $[0, r^*]$. Each $z_k$ is strictly
increasing, $p_w$ is strictly decreasing and $p_s$ strictly increasing on $[0, r^*]$, so $g$ is strictly decreasing; it is
continuous because the $z_k$ and the price paths are. **Its endpoint signs.** At $r = 0$ both prices equal $\bar p > c$, so,
as for [Proposition 1](discrimination-reduces-welfare-when-strong-demand-is-at-least-as-convex.md), $g(0)$ has the sign of $\alpha_w(\bar p) - \alpha_s(\bar p) > 0$. At
$r = r^*$, $z_k(p_k^*) = (p_k^* - c)/(2 - \sigma_k(p_k^*))$ as in
[Proposition 2](discrimination-raises-welfare-when-weak-inverse-demand-is-more-convex.md); with
$0 < p_w^* - c < p_s^* - c$ and $0 < 2 - \sigma_s(p_s^*) \le 2 - \sigma_w(p_w^*)$ this gives $g(r^*) < 0$. **The peak.**
By the intermediate value theorem $g$ has exactly one zero $\hat r \in (0, r^*)$, with $g > 0$ on $[0, \hat r)$ and $g < 0$ on
$(\hat r, r^*]$. By [the marginal welfare effect and the welfare-to-curvature ratios](welfare-effect-and-the-ratio-difference.md),
$W'$ has the sign of $g$ on $(0, r^*)$. $W$ is continuous on $[0, r^*]$, as for Proposition 1, and the mean value theorem on
subintervals of $[0, \hat r]$ and of $[\hat r, r^*]$ gives the monotonicity.

## Depends on

- [Monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md)
- [Increasing ratio condition](increasing-ratio-condition.md)
- [Curvature of inverse demand in third-degree discrimination](curvature-of-inverse-demand.md)
- [Price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md)

## Proof depends on

- [Marginal welfare effect and the welfare-to-curvature ratios](welfare-effect-and-the-ratio-difference.md)
- [Discrimination reduces welfare when strong-market demand is at least as convex](discrimination-reduces-welfare-when-strong-demand-is-at-least-as-convex.md)
- [Discrimination raises welfare when weak-market inverse demand is more convex at the discriminatory prices](discrimination-raises-welfare-when-weak-inverse-demand-is-more-convex.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section II, Proposition 3 ("Given the IRC, if
  (i) direct demand in the weak market is more convex than demand in the strong market at the non-discriminatory
  price, and (ii) inverse demand in the strong market is at least as convex as that in the weak market at the
  discriminatory prices, then welfare rises initially as the degree of discrimination increases, and then falls"), and
  its proof ((i) implies $W'(0) > 0$, (ii) implies $W'(r^*) < 0$, and the Lemma gives a unique $\hat r$). The source's proof
  goes through its Lemma; this page uses instead the strict monotonicity and the continuity of $z_k$, and the continuity
  of $z_w$ and $z_s$ on $J$ is a hypothesis stated by this page.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
