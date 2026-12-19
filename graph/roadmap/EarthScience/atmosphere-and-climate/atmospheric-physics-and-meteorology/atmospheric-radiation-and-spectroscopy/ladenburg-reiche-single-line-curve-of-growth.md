# Ladenburg–Reiche curve of growth for an isolated Lorentz absorption line

**Theorem.** An isolated Lorentz line of strength $S$ and half-width $\alpha_L$ acting on absorber amount $m$ has equivalent width $W = 2\pi\alpha_L\,u e^{-u}(I_0(u) + I_1(u))$ with $u = Sm/(2\pi\alpha_L)$; it grows linearly ($W \approx Sm$) for weak lines and as a square root ($W \approx 2\sqrt{S m \alpha_L}$) for strong ones.

Let a line with strength $S > 0$ and [Lorentz profile](lorentz-pressure-broadening-and-voigt-line-profile.md) $f_L$ of half-width $\alpha_L > 0$ act on an absorber amount $m \ge 0$ (mass per unit area along the path), so the monochromatic [optical depth](../../optical-depth-and-transmission/optical-depth.md) is $S m f_L(\nu - \nu_0)$. The equivalent width is

$$
W(m) = \int_{\mathbb{R}} \bigl(1 - e^{-S m f_L(\nu - \nu_0)}\bigr)\,d\nu .
$$

Let $I_0$ and $I_1$ be the modified Bessel functions of the first kind and $u = Sm/(2\pi\alpha_L) \ge 0$.

**Statement.** Under these hypotheses

$$
W = 2\pi\alpha_L\,L(u), \qquad L(u) = u\,e^{-u}\bigl(I_0(u) + I_1(u)\bigr),
$$

$W$ is strictly increasing in $m$ with $W(0) = 0$, $W/(Sm) \to 1$ as $u \to 0^{+}$, and $W/(2\sqrt{S m \alpha_L}) \to 1$ as $u \to \infty$.

**Proof.** Differentiating under the integral and substituting $\nu - \nu_0 = \alpha_L\tan t$, so that $f_L = \cos^2 t/(\pi\alpha_L)$ and $S m f_L = u(1 + \cos 2t)$,

$$
\frac{dW}{du} = \frac{2\pi\alpha_L}{\pi}\int_{-\pi/2}^{\pi/2} e^{-u(1 + \cos 2t)}\,dt = 2\pi\alpha_L\,e^{-u} I_0(u) > 0,
$$

using $\int_{-\pi/2}^{\pi/2} e^{-u\cos 2t}\,dt = \pi I_0(u)$; differentiation under the integral is justified because the $u$-derivative of the integrand is dominated by the integrable envelope $2\pi\alpha_L f_L$. For $u > 0$ the identities $I_0' = I_1$ and $I_1' = I_0 - I_1/u$ give $L'(u) = e^{-u} I_0(u)$. Both $W$ and $2\pi\alpha_L L$ are continuous on $[0, \infty)$ and vanish at $u = 0$, so they agree for $u > 0$ and, by continuity, at $u = 0$. The weak limit follows from $L(u) = u + O(u^2)$; the strong limit from $I_0(u) + I_1(u) \sim 2e^u/\sqrt{2\pi u}$, which gives $L(u) \sim \sqrt{2u/\pi}$ and $2\pi\alpha_L\sqrt{2u/\pi} = 2\sqrt{S m \alpha_L}$.

The weak regime is optically thin at line centre; in the strong regime the centre is saturated and absorption grows only through the Lorentz wings.

## Depends on

- [Optical depth of an absorbing layer](../../optical-depth-and-transmission/optical-depth.md)
- [Lorentz pressure-broadened and Voigt molecular absorption line profiles](lorentz-pressure-broadening-and-voigt-line-profile.md)

## Proof depends on

- [Lorentz pressure-broadened and Voigt molecular absorption line profiles](lorentz-pressure-broadening-and-voigt-line-profile.md)

## Sources

- R. M. Goody and Y. L. Yung, Atmospheric Radiation: Theoretical Basis, 2nd ed., Oxford University Press (1989), Section 4.2.1, [DOI:10.1093/oso/9780195051346.001.0001](https://doi.org/10.1093/oso/9780195051346.001.0001)
