# Discrimination raises welfare when weak-market inverse demand is more convex at the discriminatory prices

In [monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md), with interval
$J$, demands $q_k$, profit functions $\pi_k$, consumer surpluses $CS_k$, discriminatory prices $p_1^* \ne p_2^*$, weak
market $w$ (the lower discriminatory price), strong market $s$, uniform price $\bar p$ and the
[curvatures of inverse demand](curvature-of-inverse-demand.md) $\sigma_k$, suppose that each $q_k$ is integrable on
$[x, \infty)$ for every $x \in J$ and that the [increasing ratio condition](increasing-ratio-condition.md) holds. If

$$\frac{p_w^* - c}{2 - \sigma_w(p_w^*)} \;\ge\; \frac{p_s^* - c}{2 - \sigma_s(p_s^*)},$$

then full discrimination yields strictly higher social welfare than uniform pricing:

$$CS_w(p_w^*) + \pi_w(p_w^*) + CS_s(p_s^*) + \pi_s(p_s^*) \;>\; CS_w(\bar p) + \pi_w(\bar p) + CS_s(\bar p) + \pi_s(\bar p) .$$

Moreover, along the [price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md), extended by
$p_w(r^*) = p_w^*$, welfare $W(r)$ is strictly increasing on $[0, r^*]$, where $r^* = p_s^* - p_w^*$.

**The ratios at the discriminatory prices.** At $p_k^*$, $\pi_k'(p_k^*) = 0$, so by the curvature of inverse demand
$L(p_k^*)\,\alpha_k(p_k^*) = \sigma_k(p_k^*) < 2$, and the welfare-to-curvature ratio is
$z_k(p_k^*) = (p_k^* - c)/(2 - \sigma_k(p_k^*))$; the hypothesis reads $z_w(p_w^*) \ge z_s(p_s^*)$. **The sign along the
path.** For $r \in (0, r^*)$ the price paths give $p_w^* < p_w(r)$ and $p_s(r) < p_s^*$, and each $z_k$ is strictly
increasing on $J$, so $z_w(p_w(r)) > z_w(p_w^*) \ge z_s(p_s^*) > z_s(p_s(r))$. By
[the marginal welfare effect and the welfare-to-curvature ratios](welfare-effect-and-the-ratio-difference.md),
$W'(r) > 0$ on $(0, r^*)$. As shown for [Proposition 1](discrimination-reduces-welfare-when-strong-demand-is-at-least-as-convex.md), $W$ is continuous on
$[0, r^*]$, and the mean value theorem gives strict increase; $W(0)$ and $W(r^*)$ are the uniform and the discriminatory
welfare.

## Depends on

- [Monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md)
- [Increasing ratio condition](increasing-ratio-condition.md)
- [Curvature of inverse demand in third-degree discrimination](curvature-of-inverse-demand.md)
- [Price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md)

## Proof depends on

- [Marginal welfare effect and the welfare-to-curvature ratios](welfare-effect-and-the-ratio-difference.md)
- [Discrimination reduces welfare when strong-market demand is at least as convex](discrimination-reduces-welfare-when-strong-demand-is-at-least-as-convex.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section II, Proposition 2 ("Given the IRC, if
  $(p_w^* - c)/(2 - \sigma_w^*) \ge (p_s^* - c)/(2 - \sigma_s^*)$ … then welfare is higher with discrimination"), and its
  proof: from (5) and $L^*\alpha^* = \alpha^*/\eta^* = \sigma^*$, the left-derivative of $W$ at $r^*$ has the sign of
  $z_w(p_w^*) - z_s(p_s^*)$. The source's proof goes through its Lemma; this page proves the proposition from the strict
  monotonicity of $z_k$ along the price paths instead, which needs no second derivative of $W$. The increasing ratio
  condition is read as strict, as stated on its page.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
