# Discrimination raises total output with constant-elasticity demands

Let a monopolist with marginal cost $c > 0$ sell in two markets $w$ and $s$ with constant-elasticity demands
$q_i(p) = A_i p^{-\eta_i}$ for $p > 0$, where $A_i > 0$ and $\eta_w > \eta_s > 1$. Let $p_i^* = c\eta_i/(\eta_i - 1)$, the
price maximizing $(p - c)q_i(p)$ over $p > 0$, and let $\bar p > 0$ satisfy the first-order condition for a single price,

$$\sum_{i \in \{w, s\}} \bigl[q_i(\bar p) + (\bar p - c)\,q_i'(\bar p)\bigr] = 0 .$$

Then $p_w^* < \bar p < p_s^*$, and total output is strictly higher with discrimination:
$q_w(p_w^*) + q_s(p_s^*) > q_w(\bar p) + q_s(\bar p)$.

**The prices.** $q_i(p) + (p - c)q_i'(p) = q_i(p)\bigl(1 - \eta_i(p - c)/p\bigr)$ is positive for $p < p_i^*$ and negative for
$p > p_i^*$, which also shows that $p_i^*$ is the unique maximizer of $(p - c)q_i$. Since $\eta_w > \eta_s$, $p_w^* < p_s^*$,
and the first-order condition can hold only where the two terms have opposite signs, that is for
$p_w^* < \bar p < p_s^*$. **The harmonic-mean path.** For $m \in [0, 1]$ put $x_i(m) = m/p_i^* + (1 - m)/\bar p > 0$ and
$\rho_i(m) = 1/x_i(m)$, so that $\rho_i(0) = \bar p$ and $\rho_i(1) = p_i^*$, and let
$\tilde Q(m) = \sum_i q_i(\rho_i(m)) = \sum_i A_i\, x_i(m)^{\eta_i}$. Each $x_i$ is affine with nonzero slope
$b_i = 1/p_i^* - 1/\bar p$, so

$$\tilde Q''(m) = \sum_i A_i \eta_i(\eta_i - 1)\,x_i^{\eta_i - 2} b_i^2 > 0.$$

**The derivative at
zero.** Using $1/p_i^* = (\eta_i - 1)/(c\eta_i)$,

$$\tilde Q'(0) = \sum_i A_i \eta_i \bar p^{\,1 - \eta_i} b_i = \frac{\bar p}{c}\sum_i q_i(\bar p)\Bigl(\eta_i\frac{\bar p - c}{\bar p} - 1\Bigr)
= -\frac{\bar p}{c}\sum_i \bigl[q_i(\bar p) + (\bar p - c)q_i'(\bar p)\bigr] = 0 .$$

By the mean value theorem $\tilde Q'$ is strictly increasing, so $\tilde Q' > 0$ on $(0, 1]$, and by the mean value theorem
again $\tilde Q(1) > \tilde Q(0)$.

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section IV, Proposition 6(i) ("When demand
  functions have constant elasticities: (i) total output is higher with discrimination"), equation (10) (the harmonic-mean
  price $\rho_i$), and Appendix, part D(i) ($\tilde Q$ strictly convex in $m$ with $\tilde Q'(0) = 0$ by the first-order condition
  for $\bar p$). This page states the uniform price through its first-order condition, assumes $c > 0$ (the source's
  computation divides by $c$) and $\eta_w \ne \eta_s$ (otherwise the prices coincide), and derives the strict convexity from
  the second derivative.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
