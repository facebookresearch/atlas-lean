# Discrimination and welfare with constant curvature of inverse demand

In [monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md), with interval
$J$, demands $q_k$, consumer surpluses $CS_k$, profit functions $\pi_k$, elasticities $\varepsilon_k$, Lerner index $L$,
discriminatory prices $p_1^* \ne p_2^*$, weak market $w$, strong market $s$ and uniform price $\bar p$, suppose that each
$q_k$ is integrable on $[x, \infty)$ for every $x \in J$ and that the
[curvature of inverse demand](curvature-of-inverse-demand.md) $\sigma_k$ is constant on $J$ in each market. Let
$W^* = \sum_k \bigl(CS_k(p_k^*) + \pi_k(p_k^*)\bigr)$ and $\bar W = \sum_k \bigl(CS_k(\bar p) + \pi_k(\bar p)\bigr)$.

1. If $1 > \sigma_s \ge \sigma_w$ and $L(\bar p)\,\varepsilon_w(\bar p)\,\sigma_w \le 1$, then $W^* < \bar W$: discrimination
   reduces welfare.
2. If $\sigma_w \ge \sigma_s > 1$ and $L(\bar p)\,\varepsilon_s(\bar p)\,\sigma_s \ge 1$, then $W^* > \bar W$: discrimination
   raises welfare.

**The path.** Let $h$, $V$ and $\delta$ be as in
[the quantity-restriction path with constant curvature of inverse demand](quantity-restriction-path-with-constant-inverse-demand-curvature.md),
so that $V(p_w^*) = W^*$, $V(\bar p) = \bar W$, $V'$ has the sign opposite to $\delta$ on $(p_w^*, \bar p)$, and

$$\delta(\bar p) = (\bar p - c)\bigl[1/(2 - \sigma_w) - 1/(2 - \sigma_s)\bigr],$$

which has the sign of $\sigma_w - \sigma_s$ because
$\bar p > c$ and $\sigma_k < 2$. **The slope of $\delta$.** For $p \in J$ with $p > 0$,

$$\frac{d}{dp}\bigl[(p - c)q_k'(p)\bigr] = q_k'(p)\bigl(1 - \sigma_k L(p)\varepsilon_k(p)\bigr),$$

because
$(p - c)q_k''/q_k' = -\sigma_k L\varepsilon_k$. With $h' = -\kappa$, $\kappa > 0$,

$$\delta'(x) = \frac{q_w'(x)}{q_w'(\bar p)}\,\frac{1 - \sigma_w L\varepsilon_w(x)}{2 - \sigma_w}
+ \kappa\,\frac{q_s'(h(x))}{q_s'(\bar p)}\,\frac{1 - \sigma_s L\varepsilon_s(h(x))}{2 - \sigma_s},$$

with positive coefficients. **The Lerner terms.** $\pi_k'(p) = q_k(p)\bigl(1 - L(p)\varepsilon_k(p)\bigr)$, and $\pi_k$ is
strictly concave with $\pi_k'(p_k^*) = 0$, so $L\varepsilon_w \ge 1$ on $[p_w^*, \bar p]$ and $L\varepsilon_s \le 1$ on
$[\bar p, p_s^*]$, where all prices exceed $c \ge 0$. For such prices

$$\frac{d}{dp}(L\varepsilon_k) = \bigl(-q_k'/q_k\bigr)\bigl(1 + L\varepsilon_k(1 - \sigma_k)\bigr).$$

**Part 1.** In the strong market $\sigma_s L\varepsilon_s \le \max(\sigma_s, 0) < 1$. In the weak market, if $\sigma_w \le 0$
then $\sigma_w L\varepsilon_w \le 0$; otherwise $0 < \sigma_w < 1$, so $L\varepsilon_w$ is increasing and

$$\sigma_w L\varepsilon_w(x) \le \sigma_w L(\bar p)\varepsilon_w(\bar p) \le 1.$$

Hence $\delta' > 0$ on $[p_w^*, \bar p]$, and by the
mean value theorem $\delta(x) < \delta(\bar p) \le 0$ for $x < \bar p$; so $V' > 0$ on $(p_w^*, \bar p)$, and $V(p_w^*) < V(\bar p)$.
**Part 2.** In the weak market $\sigma_w L\varepsilon_w \ge \sigma_w > 1$. In the strong market
$1 + L\varepsilon_s(1 - \sigma_s) \ge 2 - \sigma_s > 0$, so $L\varepsilon_s$ is increasing on $[\bar p, p_s^*]$ and

$$\sigma_s L\varepsilon_s(y) \ge \sigma_s L(\bar p)\varepsilon_s(\bar p) \ge 1.$$

Hence $\delta' < 0$, $\delta(x) > \delta(\bar p) \ge 0$ for
$x < \bar p$, $V' < 0$ on $(p_w^*, \bar p)$, and $V(p_w^*) > V(\bar p)$.

## Depends on

- [Monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md)
- [Curvature of inverse demand in third-degree discrimination](curvature-of-inverse-demand.md)

## Proof depends on

- [The quantity-restriction path with constant curvature of inverse demand](quantity-restriction-path-with-constant-inverse-demand-curvature.md)
- [The uniform price lies between the discriminatory prices](uniform-price-between-discriminatory-prices.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section IV, Proposition 5 ("With constant
  curvature of inverse demand: (i) If $1 > \sigma_s \ge \sigma_w$ and $L(\bar p)\eta_w(\bar p)\sigma_w \le 1$, discrimination reduces
  welfare. (ii) If $\sigma_w \ge \sigma_s > 1$ and $L(\bar p)\eta_s(\bar p)\sigma_s \ge 1$, discrimination raises welfare"), and
  Appendix, part C (the derivative of $\delta$, the sign of $1 - L\eta\sigma$ in each market, and $L\eta$ increasing in $p$).
  The source writes $\eta$ for the elasticity. Where the appendix assumes that $L\eta$ is increasing (and, for
  $\sigma > 1$, argues it from the generic constant-curvature demand), this page derives the needed monotonicity from
  the sign of $1 + L\eta(1 - \sigma)$ on the relevant price ranges, where $L\eta \le 1$ in the strong market by the
  concavity of profit. $\sigma_k < 2$ follows from constant curvature and the concavity of profit at $p_k^*$.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
