# Discrimination with exponential and linear demands

Take [monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md) with marginal
cost $c \ge 0$, exponential demand $q_1(p) = B e^{-p/b}$ in market 1 and linear demand $q_2(p) = \max(a - p, 0)$ in market
2, where $B > 0$, $b > 0$ and $a > c$, on the price interval $J = (c, \min(a, c + 2b))$. Then the model's assumptions hold
on $J$, each $q_k$ is integrable on $[x, \infty)$ for every $x \in J$, the
[increasing ratio condition](increasing-ratio-condition.md) holds, and on $J$

$$\varepsilon_1(p) = \alpha_1(p) = \frac{p}{b}, \quad \sigma_1(p) = 1, \qquad \alpha_2(p) = \sigma_2(p) = 0,$$

with the [curvature of inverse demand](curvature-of-inverse-demand.md) $\sigma_k$. Write $p_1^* = b + c$ and
$p_2^* = (a + c)/2$ for the maximizers of $\pi_1$ and $\pi_2$ on $\mathbb{R}$.

1. If $b > (a - c)/2$ and $a > b + c$, then $p_2^* < p_1^*$ both lie in $J$, market 1 is the strong market, and full
   discrimination yields strictly lower social welfare than uniform pricing.
2. If $(a - c)/4 < b < (a - c)/2$, then $p_1^* < p_2^*$ both lie in $J$, market 1 is the weak market, and full
   discrimination yields strictly higher social welfare than uniform pricing.

In both cases the uniform price $\bar p$ exists in $J$, strictly between $p_1^*$ and $p_2^*$, so both markets are served.

**The model on $J$.** On $J$, $q_1 > 0$ with $q_1' = -q_1/b$ and $q_1'' = q_1/b^2$, and $q_2 = a - p > 0$ with
$q_2' = -1$ and $q_2'' = 0$. Then $\pi_1''(p) = 2q_1' + (p - c)q_1'' = (q_1/b^2)(p - c - 2b) < 0$ and $\pi_2'' = -2 < 0$, and
$q_1$ and $q_2$ are integrable on every $[x, \infty)$. The formulas for $\varepsilon_1$, $\alpha_1$, $\sigma_1 = q_1q_1''/(q_1')^2$
and for market 2 follow directly. **The ratios.** $z_1(p) = (p - c)q_1'/\pi_1'' = b(p - c)/(2b - (p - c))$ and
$z_2(p) = (p - c)/2$, both strictly increasing on $J$, where $0 < p - c < 2b$. **The discriminatory prices.**
$\pi_1'(p) = q_1(1 - (p - c)/b)$ vanishes only at $b + c$, and $\pi_2'(p) = a + c - 2p$ only at $(a + c)/2$. In case 1,
$p_2^* < p_1^* = b + c < \min(a, c + 2b)$; in case 2, $p_2^* = (a + c)/2 < c + 2b$ because $b > (a - c)/4$, and
$p_2^* < a$ because $a > c$; in both, the larger of the two is in $J$, and so is the smaller. **The uniform price.**
$\pi_1' + \pi_2'$ is continuous and strictly decreasing on $J$, positive at the smaller and negative at the larger
discriminatory price, so by the intermediate value theorem it has exactly one zero $\bar p$ between them, which maximizes
the strictly concave $\pi_1 + \pi_2$ on $J$. **Case 1.** Market 1 has the higher discriminatory price, so it is the strong
market $s$ and market 2 the weak market $w$. At $\bar p$, $\alpha_s(\bar p) = \bar p/b > 0 = \alpha_w(\bar p)$, so
[Proposition 1](discrimination-reduces-welfare-when-strong-demand-is-at-least-as-convex.md) applies. **Case 2.** Market 1
is the weak market, and

$$\frac{p_w^* - c}{2 - \sigma_w(p_w^*)} = \frac{b}{2 - 1} = b \;>\; \frac{a - c}{4} = \frac{(a - c)/2}{2 - 0} = \frac{p_s^* - c}{2 - \sigma_s(p_s^*)},$$

so [Proposition 2](discrimination-raises-welfare-when-weak-inverse-demand-is-more-convex.md) applies.

## Depends on

- [Monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md)
- [Curvature of inverse demand in third-degree discrimination](curvature-of-inverse-demand.md)
- [Increasing ratio condition](increasing-ratio-condition.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Discrimination reduces welfare when strong-market demand is at least as convex](discrimination-reduces-welfare-when-strong-demand-is-at-least-as-convex.md)
- [Discrimination raises welfare when weak-market inverse demand is more convex at the discriminatory prices](discrimination-raises-welfare-when-weak-inverse-demand-is-more-convex.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section II, Example 1 (exponential and linear
  demands: $q_1 = Be^{-p/b}$, $\sigma_1 = 1$, $\alpha_1 = \eta_1 = p/b$, $p_1^* = b + c$; $q_2 = a - p$, $\alpha_2 = \sigma_2 = 0$,
  $p_2^* = (a + c)/2$; "Proposition 1 applies if $b > (a - c)/2$ … The weak market is served with non-discriminatory pricing
  if (but not only if) $a > b + c$"), and after Proposition 2 ("Proposition 2 applies if $(a - c)/2 > b \ge (a - c)/4$"). This
  page states the second range with $b > (a - c)/4$: at $b = (a - c)/4$ the strong-market price $p_2^* = c + 2b$ is where
  $\pi_1'' = 0$, so the model's strict concavity of $\pi_1$ on an interval containing both discriminatory prices fails.
  The linear demand is written $\max(a - p, 0)$ so that it is defined, and consumer surplus finite, at every price; the
  interval $J$ is chosen by this page.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
