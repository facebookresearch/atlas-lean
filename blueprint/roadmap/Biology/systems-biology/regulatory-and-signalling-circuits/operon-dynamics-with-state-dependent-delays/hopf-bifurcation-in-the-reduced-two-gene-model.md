# Hopf bifurcation in the reduced two-gene model

This page concerns a two-gene activation–inhibition network with transcriptional and translational delays, in the quasi-steady-state reduction where mRNA is fast. It asks for which total delays a positive steady state of the reduced model is stable, and at which delay it can lose stability.

**Model.** Gene $a$ is activated by protein $P_b$ and gene $b$ is repressed by protein $P_a$. With
Hill functions $h^{+}(p; \theta, n) = p^n/(\theta^n + p^n)$ and $h^{-}(p; \theta, n) = \theta^n/(\theta^n + p^n)$,
protein concentrations $p_a, p_b$, transcriptional delays $\tau_{ra}, \tau_{rb} \ge 0$ and
translational delays $\tau_{pa}, \tau_{pb} \ge 0$, the quasi-steady-state reduction (fast mRNA) of the delayed model is

$$\dot p_a = k_a' h^{+}\bigl(p_b(t - \tau_{ra} - \tau_{pa}); \theta_b, n_b\bigr) - \delta_a p_a, \qquad
\dot p_b = k_b' h^{-}\bigl(p_a(t - \tau_{rb} - \tau_{pb}); \theta_a, n_a\bigr) - \delta_b p_b$$

with $k_i' = m_i k_i/\gamma_i$. Here, for $i = a, b$, $m_i$ is the maximum transcription rate, $k_i$ the translation rate, $\gamma_i$ the mRNA degradation rate and $\delta_i > 0$ the protein degradation rate. The constants $\theta_a, \theta_b$ are the inhibition and activation coefficients, and the integers $n_a, n_b$ are the Hill coefficients.

**Combined delay.** Shifting time in $p_b$ shows that only the total delay
$\tau = \tau_{ra} + \tau_{pa} + \tau_{rb} + \tau_{pb}$ matters. Linearizing the reduced model at a
positive steady state $(\bar p_a, \bar p_b)$ gives the characteristic equation

$$(\lambda + \delta_a)(\lambda + \delta_b) + D\, e^{-\lambda\tau} = 0, \qquad
D = n_a n_b \delta_a \delta_b \frac{\bar p_a^{\,n_a}}{\theta_a^{n_a} + \bar p_a^{\,n_a}} \cdot
\frac{\theta_b^{n_b}}{\theta_b^{n_b} + \bar p_b^{\,n_b}} > 0 .$$

**Theorem.** If $\delta_a \delta_b \ge D$, the steady state is stable for every delay $\tau \ge 0$. If
$\delta_a \delta_b < D$, let

$$\omega_0^2 = \tfrac{1}{2}\Bigl(-(\delta_a^2 + \delta_b^2) + \sqrt{(\delta_a^2 - \delta_b^2)^2 + 4D^2}\Bigr)$$

and let $\tau_0$ be the smallest $\tau > 0$ with $D\cos(\omega_0\tau) = \omega_0^2 - \delta_a\delta_b$ and
$D\sin(\omega_0\tau) = (\delta_a + \delta_b)\omega_0$. Then the steady state is stable for
$0 \le \tau < \tau_0$, unstable for $\tau > \tau_0$, and undergoes a Hopf bifurcation at $\tau = \tau_0$.

## Expansion

At $\tau = 0$ the reduced characteristic polynomial $\lambda^2 + (\delta_a + \delta_b)\lambda +
\delta_a\delta_b + D$ has roots with negative real parts, so the undelayed two-gene loop cannot
oscillate, and $\lambda = 0$ is never a root; stability can only be lost by a pair $\lambda = \pm i\omega$.
Substituting $\lambda = i\omega$ and eliminating $\tau$ gives $h(\omega^2) = \omega^4 + (\delta_a^2 +
\delta_b^2)\omega^2 + \delta_a^2\delta_b^2 - D^2 = 0$, which has a positive root exactly when
$\delta_a\delta_b < D$. Along that root $\operatorname{sgn}\, \mathrm{Re}\, d\lambda/d\tau =
\operatorname{sgn}\, h'(\omega_0^2) > 0$, so every crossing is from left to right and stability, once
lost at $\tau_0$, is never regained. Fast protein degradation (large $\delta_a\delta_b$) or weak
feedback gain (small $D$) therefore makes the network robust to arbitrary delays, while slow
turnover with strong regulation turns transcription and translation delays into sustained
oscillations.

## Sources

- K. Parmar, K. B. Blyuss, Y. N. Kyrychko, S. J. Hogan, "Time-Delayed Models of Gene Regulatory
  Networks", Computational and Mathematical Methods in Medicine 2015 (2015) 347273, Section 4,
  Theorem 1, <https://doi.org/10.1155/2015/347273> (PMC4632181).
