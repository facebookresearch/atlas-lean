# Symmetric Ss bands

In the [island economy with Ss price setting](island-economy-with-ss-price-setting.md), let $\bar\mu = \varepsilon/(\varepsilon - 1)$ be the frictionless markup, let bars denote values
in the nonstochastic steady state, so that $\bar P = \bar\mu\bar W$, and let

$$\chi_2 = \frac12\cdot\frac{\varepsilon^{1-\varepsilon}}{(\varepsilon - 1)^{-\varepsilon}},\qquad \kappa_0 = \chi_2\bar Y\Bigl(\frac{\bar W}{\bar P}\Bigr)^{1-\varepsilon} .$$

Suppose, as in the source's quadratic approximation, that the target $Q^*_t$ satisfies the first-order condition (22),

$$E_t\sum_{i\ge0}(\alpha\beta)^i\Bigl(\ln\frac{Q^*_tX_t}{W_{t+i}} - \ln\bar\mu\Bigr) = 0,$$

and that, for $J = H, L$, the trigger $Q^J_t$ satisfies the value-matching condition

$$E_t\sum_{i\ge0}(\alpha\beta)^i\kappa_0\Bigl(\ln\frac{Q^J_tX_t}{W_{t+i}} - \ln\bar\mu\Bigr)^2 = E_t\sum_{i\ge0}(\alpha\beta)^i\kappa_0\Bigl(\ln\frac{Q^*_tX_t}{W_{t+i}} - \ln\bar\mu\Bigr)^2 + b,$$

with $Q^L_t < Q^*_t < Q^H_t$, $b > 0$ and $0 < \alpha\beta < 1$. Then, as in the source's equations (25)–(26),

$$\ln Q^H_t = \ln Q^*_t + \sqrt{(1 - \alpha\beta)\frac{b}{\kappa_0}} = \ln Q^*_t + \sqrt{\frac{2(1 - \alpha\beta)}{\varepsilon - 1}\cdot\frac{b}{\bar Y}},$$

$$\ln Q^L_t = \ln Q^*_t - \sqrt{(1 - \alpha\beta)\frac{b}{\kappa_0}} = \ln Q^*_t - \sqrt{\frac{2(1 - \alpha\beta)}{\varepsilon - 1}\cdot\frac{b}{\bar Y}} .$$

So the bands are symmetric about the target, with half-width of order $\sqrt b$.

*Proof.* Write $a_i = \ln(Q^*_tX_t/W_{t+i}) - \ln\bar\mu$ and $\delta = \ln Q^J_t - \ln Q^*_t$. Then $\ln(Q^J_tX_t/W_{t+i}) - \ln\bar\mu = a_i + \delta$, and

$$E_t\sum_{i\ge0}(\alpha\beta)^i\kappa_0\bigl[(a_i + \delta)^2 - a_i^2\bigr] = 2\kappa_0\delta E_t\sum_{i\ge0}(\alpha\beta)^ia_i + \frac{\kappa_0\delta^2}{1 - \alpha\beta} = \frac{\kappa_0\delta^2}{1 - \alpha\beta},$$

by the first-order condition. Setting this equal to $b$ gives $\delta = \pm\sqrt{(1 - \alpha\beta)b/\kappa_0}$, with the sign fixed by the ordering of the triggers.
For the second form, $(\bar W/\bar P)^{1-\varepsilon} = \bar\mu^{\varepsilon-1}$, so

$$\kappa_0 = \chi_2\bar\mu^{\varepsilon-1}\bar Y = \tfrac12(\varepsilon - 1)\bar Y .\qquad\square$$

The source obtains the quadratic objective, the first-order condition and the value-matching condition from Proposition 1 and a second-order
approximation of profits, its equations (21)–(24); those approximations are taken from the source as given. Its formula for the frequency of price
adjustment in Section VI.A is not stated here. The proof is this page's own.

## Depends on

- [Island economy with Ss price setting](island-economy-with-ss-price-setting.md)

## Proof depends on

None.

## Sources

- M. Gertler and J. Leahy, "A Phillips curve with an Ss foundation", *Journal of Political Economy* 116(3):533–572, 2008, <https://doi.org/10.1086/589522>, Section IV.B.2, equations (21)–(26) (pp.548–551).
