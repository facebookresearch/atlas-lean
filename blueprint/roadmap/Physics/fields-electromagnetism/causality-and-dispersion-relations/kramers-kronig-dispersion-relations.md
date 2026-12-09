# Kramers–Kronig dispersion relations

For a causal real-response susceptibility $\hat\chi(\omega)$ holomorphic on $\operatorname{Im}\omega > 0$ with algebraic decay at infinity and Hölder continuity on $\mathbb{R}$, the real and imaginary parts form a Hilbert-transform pair determining dispersion completely from absorption and vice versa.

**Theorem (Kramers–Kronig).** Let $\hat\chi : \overline{\mathbb{C}}_+ \to \mathbb{C}$ be holomorphic on $\mathbb{C}_+ = \{\operatorname{Im}\omega > 0\}$, continuous on $\overline{\mathbb{C}}_+$, and satisfy:

- crossing symmetry $\hat\chi(-\bar\omega) = \overline{\hat\chi(\omega)}$ on $\overline{\mathbb{C}}_+$;
- power-law decay $|\hat\chi(\omega)| \le C(1 + |\omega|)^{-\alpha}$ on $\overline{\mathbb{C}}_+$ for some constants $C > 0$ and $\alpha > 0$; and
- local Hölder continuity of $\hat\chi|_{\mathbb{R}}$ near $\omega \in \mathbb{R}$ (with exponent $\beta \in (0, 1]$).

Then at every real frequency $\omega \in \mathbb{R}$, the Cauchy principal-value integrals in the next two displays converge and satisfy the **Kramers–Kronig relations**:

$$
\operatorname{Re}\hat\chi(\omega) = \frac{1}{\pi}\,\mathrm{P.V.}\int_{-\infty}^{\infty} \frac{\operatorname{Im}\hat\chi(\omega')}{\omega' - \omega}\,d\omega' = \frac{2}{\pi}\,\mathrm{P.V.}\int_0^{\infty} \frac{\omega'\,\operatorname{Im}\hat\chi(\omega')}{\omega'^2 - \omega^2}\,d\omega',
$$

$$
\operatorname{Im}\hat\chi(\omega) = -\frac{1}{\pi}\,\mathrm{P.V.}\int_{-\infty}^{\infty} \frac{\operatorname{Re}\hat\chi(\omega')}{\omega' - \omega}\,d\omega'.
$$

For $\omega \neq 0$ the principal-value integral in the half-line form of the second relation also converges, and

$$
\operatorname{Im}\hat\chi(\omega) = -\frac{2\omega}{\pi}\,\mathrm{P.V.}\int_0^{\infty} \frac{\operatorname{Re}\hat\chi(\omega')}{\omega'^2 - \omega^2}\,d\omega'.
$$

In particular, in any passive medium with $\operatorname{Im}\hat\chi(\omega') \ge 0$ for $\omega' > 0$, setting $\omega = 0$ yields the static-susceptibility sum rule (assuming integrability near $0$):

$$
\hat\chi(0) = \frac{2}{\pi}\int_0^\infty \frac{\operatorname{Im}\hat\chi(\omega')}{\omega'}\,d\omega' \ge 0.
$$

## Context

Universal consequence of causality in optics, electrodynamics, acoustics, and condensed-matter response theory: frequency-dependent dispersion ($\operatorname{Re}\hat\chi$) and absorption ($\operatorname{Im}\hat\chi$) cannot be prescribed independently.

## Depends on

- [Upper-half-plane analyticity of a causal linear susceptibility](causal-linear-susceptibility-analyticity.md)

## Proof depends on

- [Upper-half-plane analyticity of a causal linear susceptibility](causal-linear-susceptibility-analyticity.md)

## Expansion

Integrate $g(z) = \hat\chi(z)/(z - \omega)$ around the closed upper-half-plane contour consisting of $[-R, \omega - \varepsilon]$, the small clockwise semicircle $|z - \omega| = \varepsilon$ in $\mathbb{C}_+$, $[\omega + \varepsilon, R]$, and the large counterclockwise semicircle $|z| = R$ in $\mathbb{C}_+$. By Cauchy's theorem the total integral vanishes; the large arc contributes $O(R^{-\alpha}) \to 0$ as $R \to \infty$, and by Hölder continuity at $\omega$ the small semicircle tends to $-i\pi\hat\chi(\omega)$ as $\varepsilon \to 0^+$. Separating real and imaginary parts yields the full-line Hilbert-transform relations, and folding $(-\infty, 0)$ onto $(0, \infty)$ using evenness of $\operatorname{Re}\hat\chi$ and oddness of $\operatorname{Im}\hat\chi$ gives the half-line forms (for $\omega \neq 0$ in the second relation).

## Sources

- R. de L. Kronig, "On the theory of dispersion of X-rays", *Journal of the Optical Society of America* 12, 547–557 (1926), [doi.org](https://doi.org/10.1364/JOSA.12.000547).
- H. A. Kramers, "La diffusion de la lumière par les atomes", *Atti del Congresso Internazionale dei Fisici* 2, 545–557 (1927).
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed. (Wiley, 1999), Section 7.10, Eqs. (7.116)–(7.120), pp. 333–335.
