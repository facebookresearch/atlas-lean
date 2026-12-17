# Discrimination reduces welfare when strong-market demand is at least as convex

In [monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md), with interval
$J$, demands $q_k$, profit functions $\pi_k$, consumer surpluses $CS_k$, convexities $\alpha_k$ of direct demand,
discriminatory prices $p_1^* \ne p_2^*$, weak market $w$ (the lower discriminatory price), strong market $s$ and uniform
price $\bar p$, suppose that each $q_k$ is integrable on $[x, \infty)$ for every $x \in J$ and that the
[increasing ratio condition](increasing-ratio-condition.md) holds. If direct demand in the strong market is at least as
convex as in the weak market at the uniform price,

$$\alpha_s(\bar p) \ge \alpha_w(\bar p),$$

then full discrimination yields strictly lower social welfare than uniform pricing:

$$CS_w(p_w^*) + \pi_w(p_w^*) + CS_s(p_s^*) + \pi_s(p_s^*) \;<\; CS_w(\bar p) + \pi_w(\bar p) + CS_s(\bar p) + \pi_s(\bar p) .$$

Moreover, along the [price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md), extended by
$p_w(r^*) = p_w^*$, welfare $W(r) = \sum_k \bigl(CS_k(p_k(r)) + \pi_k(p_k(r))\bigr)$ is strictly decreasing on $[0, r^*]$,
where $r^* = p_s^* - p_w^*$.

**The ratios at the uniform price.** By [the uniform price lies between the discriminatory prices](uniform-price-between-discriminatory-prices.md),
$\bar p > c \ge 0$, so $L(\bar p) > 0$, and by the
[curvature of inverse demand](curvature-of-inverse-demand.md) each $2 - L(\bar p)\,\alpha_k(\bar p) > 0$. With
$z_k(\bar p) = (\bar p - c)/(2 - L(\bar p)\alpha_k(\bar p))$,

$$z_w(\bar p) - z_s(\bar p) = \frac{(\bar p - c)\,L(\bar p)\,\bigl(\alpha_w(\bar p) - \alpha_s(\bar p)\bigr)}{\bigl(2 - L\alpha_w\bigr)\bigl(2 - L\alpha_s\bigr)} \le 0 .$$

**The sign along the path.** For $r \in (0, r^*)$ the price paths give $p_w(r) < \bar p < p_s(r)$, and each $z_k$ is
strictly increasing on $J$, so $z_w(p_w(r)) < z_w(\bar p) \le z_s(\bar p) < z_s(p_s(r))$. By
[the marginal welfare effect and the welfare-to-curvature ratios](welfare-effect-and-the-ratio-difference.md),
$W'(r) < 0$ on $(0, r^*)$. **Continuity on $[0, r^*]$.** $F(r, x) = \pi_w'(x) + \pi_s'(x + r)$ is continuous and strictly
decreasing in $x$, and $F(r^*, p_w^*) = \pi_w'(p_w^*) + \pi_s'(p_s^*) = 0$. For small $\varepsilon > 0$,
$F(r^*, p_w^* - \varepsilon) > 0 > F(r^*, p_w^* + \varepsilon)$, so the same strict inequalities hold for $r < r^*$ near
$r^*$, and the unique root $p_w(r)$ then lies within $\varepsilon$ of $p_w^*$; the same bracket at $(0, \bar p)$ gives
continuity at $0$. Each $CS_k$ and $\pi_k$ is continuous on $J$, so $W$ is continuous on $[0, r^*]$. The mean value
theorem on each subinterval $[r_1, r_2] \subseteq [0, r^*]$ gives $W(r_2) - W(r_1) = W'(\xi)(r_2 - r_1) < 0$. Finally
$W(0)$ is welfare at $(\bar p, \bar p)$ and $W(r^*)$ welfare at $(p_w^*, p_s^*)$.

## Depends on

- [Monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md)
- [Increasing ratio condition](increasing-ratio-condition.md)
- [Price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md)

## Proof depends on

- [The uniform price lies between the discriminatory prices](uniform-price-between-discriminatory-prices.md)
- [Curvature of inverse demand in third-degree discrimination](curvature-of-inverse-demand.md)
- [Marginal welfare effect and the welfare-to-curvature ratios](welfare-effect-and-the-ratio-difference.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section II, Proposition 1 ("Given the IRC, if
  the direct demand function in the strong market is at least as convex as that in the weak market at the
  non-discriminatory price then discrimination reduces welfare"), and its proof: at $r = 0$, $p_w - c = p_s - c$ and
  $L_w = L_s$, so $[z_w(\bar p) - z_s(\bar p)]$ has the sign of $[\alpha_w(\bar p) - \alpha_s(\bar p)]$. The source's proof goes
  through its Lemma (strict quasi-concavity of welfare, from $W''$); this page proves the proposition from the strict
  monotonicity of $z_k$ along the price paths instead, which needs no second derivative of $W$. Under the source's
  reading "increasing" this page uses strictly increasing $z_k$, as stated on the increasing ratio condition page.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
