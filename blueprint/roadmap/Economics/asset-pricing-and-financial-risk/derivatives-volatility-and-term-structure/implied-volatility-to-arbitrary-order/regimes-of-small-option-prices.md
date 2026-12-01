# Regimes of small option prices

For $\kappa \ge 0$ and $v > 0$ let $F(\kappa, v) = \frac{\kappa^2}{2v^2} - \frac{\kappa}{2} + \frac{v^2}{8}$ and

$$
C_-(\kappa, v) = \Phi\Bigl(-\frac{\kappa}{v} + \frac v2\Bigr) - e^{\kappa}\Phi\Bigl(-\frac{\kappa}{v} - \frac v2\Bigr) = \frac{1}{\sqrt{2\pi}}\int_0^v e^{-F(\kappa, w)}\,dw,
\qquad C_+(\kappa, v) = 1 - C_-(\kappa, v) = \frac{1}{\sqrt{2\pi}}\int_v^\infty e^{-F(\kappa, w)}\,dw,
$$

the normalized Black–Scholes call price and covered-call price at log-strike $\kappa$ and dimensionless implied volatility
$v$, so that $C_-(\kappa, v) = \mathrm{BS}(\kappa, v^2)$ in the notation of
[implied total variance](../implied-total-variance/implied-total-variance.md). For $\kappa, u \ge 0$ let $G_\pm(\kappa, u) = \sqrt2\bigl(\sqrt{u + \kappa} \pm \sqrt u\bigr)$.

Let $(k(\theta), V(\theta))$, $\theta \ge 0$, be a path in $[0, \infty) \times (0, \infty)$ with $k$ and $V$ eventually positive;
asymptotic statements refer to $\theta \to \infty$, and $a = O(b)$ means $\limsup |a/b| < \infty$. The path is in

- *Case $(-)$* if $C_-(k, V) \to 0$, that is $L_- := \log(1/C_-(k, V)) \to \infty$, and moreover
  $\max(0, \log(1/k)) = o(L_-)$;
- *Case $(+)$* if $C_+(k, V) \to 0$, that is $L_+ := \log(1/C_+(k, V)) \to \infty$.

Case $(-)$ covers large strikes at a fixed expiry and fixed strikes at short expiries; Case $(+)$ covers fixed strikes at long
expiries.

## Depends on

- [Implied total variance](../implied-total-variance/implied-total-variance.md)

## Proof depends on

- [The volatility derivative of the Black–Scholes call is S0 φ(d₁) √T](../../part-01/black-scholes-delta-and-vega/has-deriv-at-black-scholes-call-sigma.md)

With $S_0 = T = 1$, $r = 0$ and $K = e^{\kappa}$, that page gives $\partial_vC_-(\kappa, v) = \phi(-\kappa/v + v/2) = e^{-F(\kappa, v)}/\sqrt{2\pi}$, since $(-\kappa/v + v/2)^2/2 = F(\kappa, v)$. For $\kappa \ge 0$, $C_-(\kappa, v) \to 0$ as $v \downarrow 0$ (both arguments of $\Phi$ tend to $-\infty$ if $\kappa > 0$, and $C_-(0, v) = 2\Phi(v/2) - 1$), and $C_-(\kappa, v) \to 1$ as $v \to \infty$; integrating the derivative gives both integral formulas (Gao and Lee, (3.1)–(3.3)).

## Sources

- K. Gao and R. Lee, "Asymptotics of implied volatility to arbitrary order", *Finance and Stochastics* 18(2):349–392, 2014, <https://doi.org/10.1007/s00780-013-0223-6>, Section 2.1 (asymptotic notation), Section 3 (the functions $F$, $C_\pm$ in (3.1)–(3.2) and $G_\pm$), and Section 4.1 (paths, Cases $(\pm)$ in (4.1) and condition (4.2)); Examples 4.2–4.4 for the regimes. The identity $C_-(\kappa, v) = \mathrm{BS}(\kappa, v^2)$ is immediate from the two definitions.
