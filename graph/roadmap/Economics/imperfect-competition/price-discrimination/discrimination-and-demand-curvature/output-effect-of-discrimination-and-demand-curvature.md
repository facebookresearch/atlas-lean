# Output effect of discrimination and demand curvature

In [discrimination with a bounded price difference](price-difference-constrained-discrimination.md), with weak market
$w$, strong market $s$, interval $J$, demands $q_k$, elasticities $\varepsilon_k$, Lerner index $L$, convexities
$\alpha_k$ of direct demand, [curvatures of inverse demand](curvature-of-inverse-demand.md) $\sigma_k$, discriminatory
prices $p_w^* < p_s^*$ and uniform price $\bar p$, compare total output under full discrimination,
$Q^* = q_w(p_w^*) + q_s(p_s^*)$, with total output under uniform pricing, $\bar Q = q_w(\bar p) + q_s(\bar p)$. In each part the
condition is required for every weak-market price $x$ in $(p_w^*, \bar p)$ and every strong-market price $y$ in
$(\bar p, p_s^*)$, with $\alpha_w$, $\sigma_w$ evaluated at $x$ and $\alpha_s$, $\sigma_s$ at $y$.

1. If demand in the strong market is concave and demand in the weak market less concave or convex,
   $\alpha_s \le 0$ and $\alpha_w \ge \alpha_s$, then $Q^* \ge \bar Q$.
2. If demand in the strong market is convex and demand in the weak market concave or less convex,
   $\alpha_s \ge 0$ and $\alpha_w \le \alpha_s$, then $Q^* \le \bar Q$.

Suppose moreover that $x \mapsto L(x)\,\varepsilon_k(x)$ is strictly increasing on $J$ for both markets. Then:

3. if inverse demands are convex, and more so in the weak market, $\sigma_w \ge \sigma_s \ge 0$, then $Q^* \ge \bar Q$;
4. if inverse demands are concave, and more so in the weak market, $\sigma_w \le \sigma_s \le 0$, then $Q^* \le \bar Q$.

In each part the inequality is strict when $L_w\alpha_w - L_s\alpha_s$ of the
[output effect of relaxing the price gap](output-effect-of-relaxing-the-price-gap.md) is nonzero for every
$r \in (0, r^*)$, where $r^* = p_s^* - p_w^*$.

**Along the path.** Let $p_w(r)$ and $p_s(r)$ be the
[price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md), extended by $p_w(r^*) = p_w^*$, and
$Q(r) = q_w(p_w(r)) + q_s(p_s(r))$, so that $Q(0) = \bar Q$ and $Q(r^*) = Q^*$. For $r \in (0, r^*)$ the paths give
$p_w^* < p_w(r) < \bar p < p_s(r) < p_s^*$, so $x = p_w(r)$ and $y = p_s(r)$ are in the ranges above, and $p_w(r) > c \ge 0$.
Hence $0 < L_w \le L_s$, since $L(p) = 1 - c/p$ is nondecreasing for $p > 0$. **Parts 1 and 2.** If $\alpha_s \le 0$ and
$\alpha_w \ge \alpha_s$: when $\alpha_w \ge 0$, $L_w\alpha_w \ge 0 \ge L_s\alpha_s$; when $\alpha_w < 0$,
$L_w\alpha_w \ge L_s\alpha_w \ge L_s\alpha_s$. So $L_w\alpha_w - L_s\alpha_s \ge 0$, and part 2 is symmetric. **Parts 3 and 4.** At
the discriminatory prices $L\varepsilon_k = 1$, so the monotonicity gives $L_w\varepsilon_w > 1 > L_s\varepsilon_s$, and by the
identity

$$L_w\alpha_w - L_s\alpha_s = L_w\varepsilon_w(\sigma_w - \sigma_s) + (L_w\varepsilon_w - L_s\varepsilon_s)\sigma_s$$

both
terms are $\ge 0$ in part 3 and $\le 0$ in part 4. **Integration.** By the output effect, $Q'(r)$ has the sign of
$L_w\alpha_w - L_s\alpha_s$ on $(0, r^*)$. $Q$ is continuous on $[0, r^*]$, because $q_w$, $q_s$ and the price paths are
(as shown for [Proposition 1](discrimination-reduces-welfare-when-strong-demand-is-at-least-as-convex.md)), and the mean value theorem gives
$Q^* - \bar Q = Q'(\xi)\,r^*$ for some $\xi \in (0, r^*)$.

## Depends on

- [Discrimination with a bounded price difference](price-difference-constrained-discrimination.md)
- [Curvature of inverse demand in third-degree discrimination](curvature-of-inverse-demand.md)
- [Output effect of relaxing the price gap](output-effect-of-relaxing-the-price-gap.md)

## Proof depends on

- [Price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md)
- [Discrimination reduces welfare when strong-market demand is at least as convex](discrimination-reduces-welfare-when-strong-demand-is-at-least-as-convex.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section III, Proposition 4 ("(i) If demand is
  concave in the strong market and less concave, or convex, in the weak market then output increases with
  discrimination. (ii) If demand is convex in the strong market and concave, or less convex, in the weak market then
  output decreases with discrimination. (iii) If inverse demands are convex, and more so in the weak market, then output
  increases with discrimination, while (iv) if inverse demands are concave, and more so in the weak market, output falls
  with discrimination"), and the argument before it: $L_w \le L_s$, the left-hand side of (7) for (i) and (ii), and for
  (iii) and (iv) the assumption $\tfrac{d}{dp}(L\eta) > 0$, giving $L_w\eta_w > L_s\eta_s$ for $r < r^*$, with the right-hand
  side of (7). This page states the parts with weak inequalities, as the source reads Pigou's linear case ("fits all
  interpreted weakly"), with the strict version under a nonzero output effect; it requires the conditions over the
  relevant price ranges, as the source does ("throughout the relevant range of prices"), and reads
  $\tfrac{d}{dp}(L\eta) > 0$ as strict monotonicity of $L\varepsilon_k$. The increasing ratio condition is not used.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
