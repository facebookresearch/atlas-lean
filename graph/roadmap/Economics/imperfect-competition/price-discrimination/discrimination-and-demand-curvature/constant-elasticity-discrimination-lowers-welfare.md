# Discrimination lowers welfare with constant-elasticity demands whose elasticities are close

In the setting of [discrimination raises total output with constant-elasticity demands](constant-elasticity-discrimination-raises-output.md)
(marginal cost $c > 0$, demands $q_i(p) = A_i p^{-\eta_i}$ with $\eta_w > \eta_s > 1$, discriminatory prices $p_i^*$ and a
uniform price $\bar p$ satisfying the first-order condition), let social welfare at prices $(p_w, p_s)$ be

$$W(p_w, p_s) = \sum_i \bigl[\int_{p_i}^{\infty} q_i + (p_i - c)\,q_i(p_i)\bigr],$$

and let
$s_w = q_w(\bar p)/(q_w(\bar p) + q_s(\bar p))$ be the weak market's share of output at $\bar p$. If

$$(\eta_w - \eta_s)(1 - s_w) \le 1,$$

in particular if $\eta_w - \eta_s \le 1$, then welfare is strictly lower with discrimination:
$W(p_w^*, p_s^*) < W(\bar p, \bar p)$.

**The path.** With $x_i$, $\rho_i$, $b_i$ and $\tilde Q$ as on the output page, put $\tilde W(m) = W(\rho_w(m), \rho_s(m))$. Since

$$\frac{d}{dp}\bigl[\int_p^\infty q_i + (p - c)q_i\bigr] = (p - c)q_i'(p),$$

$\tilde W'(m) = \sum_i (\rho_i - c)\,q_i'(\rho_i)\,\rho_i'(m)$, so $\tilde W'(0) = (\bar p - c)\tilde Q'(0) = 0$. **The second
derivative.** Here $\rho_i' = -b_i\rho_i^2 \ne 0$ and $\rho_i\rho_i'' = 2(\rho_i')^2$, and $q_i' = -\eta_i q_i/p$ and
$q_i'' = \eta_i(\eta_i + 1)q_i/p^2$. Writing $L(p) = (p - c)/p$,

$$\tilde W''(m) = \sum_i \bigl[(\rho_i - c)q_i'' + q_i'\bigr](\rho_i')^2 + (\rho_i - c)q_i'\rho_i''
= \sum_i -q_i'(\rho_i)\,(\rho_i')^2\,\bigl[L(\rho_i)(\eta_i - 1) - 1\bigr] .$$

**The signs.** $L$ is strictly increasing because $c > 0$, and $L(p_i^*) = 1/\eta_i$. In the strong market $\rho_s(m)$ lies
in $[\bar p, p_s^*]$, so $L(\rho_s)(\eta_s - 1) - 1 \le (\eta_s - 1)/\eta_s - 1 < 0$. In the weak market $\rho_w(m)$ lies in
$[p_w^*, \bar p]$, so $L(\rho_w)(\eta_w - 1) - 1 \le L(\bar p)(\eta_w - 1) - 1$. The first-order condition gives
$\sum_i q_i(\bar p)\bigl(1 - \eta_i L(\bar p)\bigr) = 0$, that is $1/L(\bar p) = s_w\eta_w + (1 - s_w)\eta_s$, so
$L(\bar p)(\eta_w - 1) \le 1$ exactly when $\eta_w - 1 \le s_w\eta_w + (1 - s_w)\eta_s$, which is the hypothesis. Hence the weak
term is $\le 0$, the strong term is $< 0$, and $\tilde W'' < 0$ on $[0, 1]$. **Integration.** By the mean value theorem
$\tilde W'$ is strictly decreasing, so $\tilde W' < 0$ on $(0, 1]$ and $\tilde W(1) < \tilde W(0)$. The particular case follows
from $0 < 1 - s_w < 1$.

## Depends on

- [Discrimination raises total output with constant-elasticity demands](constant-elasticity-discrimination-raises-output.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section IV, Proposition 6(ii) ("social
  welfare is lower with discrimination if the difference between the elasticities is at most 1"), and Appendix,
  part D(ii), condition (A1):
  $\eta_w - 1 \le 1/L_w(\bar p) = s_w\eta_w + (1 - s_w)\eta_s$, equivalently $(\eta_w - \eta_s)(1 - s_w) \le 1$. This page states
  (A1) as the hypothesis and the elasticity difference at most 1 as a special case, with the same standing assumptions
  as the output page.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
