# Hopf bifurcation in the complete two-gene model

This page concerns the complete two-gene activation–inhibition network, with mRNA and protein dynamics and transcriptional and translational delays. It asks when a positive steady state that is stable without delay stays stable as the total delay grows, and how it loses stability.

**Model.** Gene $a$ is activated by protein $P_b$ and gene $b$ is repressed by protein $P_a$. With
Hill functions $h^{+}(p; \theta, n) = p^n/(\theta^n + p^n)$ and $h^{-}(p; \theta, n) = \theta^n/(\theta^n + p^n)$,
mRNA concentrations $r_a, r_b$, protein concentrations $p_a, p_b$, and transcriptional and
translational delays $\tau_{ra}, \tau_{rb}, \tau_{pa}, \tau_{pb} \ge 0$, the delayed complete model is

$$\dot r_a = m_a h^{+}\bigl(p_b(t - \tau_{ra}); \theta_b, n_b\bigr) - \gamma_a r_a, \qquad
\dot r_b = m_b h^{-}\bigl(p_a(t - \tau_{rb}); \theta_a, n_a\bigr) - \gamma_b r_b,$$

$$\dot p_a = k_a r_a(t - \tau_{pa}) - \delta_a p_a, \qquad \dot p_b = k_b r_b(t - \tau_{pb}) - \delta_b p_b .$$

Here, for $i = a, b$, $m_i$ is the maximum transcription rate, $k_i$ the translation rate, $\gamma_i$ the mRNA degradation rate and $\delta_i$ the protein degradation rate, all positive. The constants $\theta_a, \theta_b$ are the inhibition and activation coefficients, and the integers $n_a, n_b$ are the Hill coefficients.

**Characteristic equation.** Linearizing the complete model at a positive steady state
$(\bar r_a, \bar r_b, \bar p_a, \bar p_b)$ gives the characteristic equation
$\lambda^4 + A\lambda^3 + B\lambda^2 + C\lambda + D_0 + D' e^{-\lambda\tau} = 0$, which depends only on
the total delay $\tau = \tau_{ra} + \tau_{pa} + \tau_{rb} + \tau_{pb}$. Its coefficients are
$A = \gamma_a + \gamma_b + \delta_a + \delta_b$,
$B = \gamma_a\gamma_b + \gamma_a\delta_a + \gamma_a\delta_b + \gamma_b\delta_a + \gamma_b\delta_b + \delta_a\delta_b$,
$C = \gamma_a\gamma_b\delta_a + \gamma_a\gamma_b\delta_b + \gamma_a\delta_a\delta_b + \gamma_b\delta_a\delta_b$,
$D_0 = \gamma_a\gamma_b\delta_a\delta_b$ and

$$D' = \frac{m_a m_b k_a k_b\, n_a n_b\, \theta_a^{n_a}\theta_b^{n_b}\, \bar p_a^{\,n_a - 1}\bar p_b^{\,n_b - 1}}{(\theta_a^{n_a} + \bar p_a^{\,n_a})^2(\theta_b^{n_b} + \bar p_b^{\,n_b})^2} > 0 .$$

Let $g(z) = (z^2 - Bz + D_0)^2 + z(C - Az)^2 - D'^2$, with derivative $g'$. Then $\lambda = i\omega$ with $\omega > 0$ is a root for some $\tau$ only if $g(\omega^2) = 0$.

**Theorem.** If the delay-free steady state is stable (Routh–Hurwitz:
$ABC - A^2(D_0 + D') - C^2 > 0$) and $g$ has a positive root, let $\tau_0$ be the least $\tau > 0$ at which the characteristic equation has a root $i\omega_0$ with $\omega_0 > 0$.
If moreover the transversality condition $g'(\omega_0^2) > 0$ holds, the steady state is stable for $0 \le \tau < \tau_0$ and loses stability through a
Hopf bifurcation at $\tau_0$.

## Remarks

The source's claims beyond the statement above. Section 3: solutions of the complete model with continuous nonnegative initial histories and $r_a(0), r_b(0) > 0$ remain nonnegative, and so do those of its quasi-steady-state reduction. The source states that they are positive for all $t > 0$, which can fail on an initial interval when an initial history vanishes there.

## Sources

- K. Parmar, K. B. Blyuss, Y. N. Kyrychko, S. J. Hogan, "Time-Delayed Models of Gene Regulatory
  Networks", Computational and Mathematical Methods in Medicine 2015 (2015) 347273, Eq. (5),
  Section 3, Section 5, Eqs. (31)–(42), Lemma 2 and Theorem 3, <https://doi.org/10.1155/2015/347273> (PMC4632181).
