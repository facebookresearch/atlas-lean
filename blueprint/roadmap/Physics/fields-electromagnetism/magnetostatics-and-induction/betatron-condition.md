# The betatron two-to-one condition

A charged particle stays on a circle of fixed radius in a growing axisymmetric magnetic field exactly when the field at the orbit grows half as fast as the average field over the disk the orbit encloses.

Let $B = B_z(r, t)\, e_z$ in the plane $z = 0$, with $B_z$ continuously differentiable on $[0, \infty) \times [0, T]$, and let the induced field be azimuthal, $E = E_\varphi(r, t)\, e_\varphi$, continuously differentiable for $r > 0$, satisfying the $z$-component of Faraday's law and regular at the axis:

$$\frac1r \frac{\partial}{\partial r}\big(r E_\varphi\big) = -\frac{\partial B_z}{\partial t} \quad (r > 0), \qquad r E_\varphi(r, t) \to 0 \ (r \to 0).$$

Let $B_{\mathrm{av}}(r, t) = \frac{2}{r^2}\int_0^r s\, B_z(s, t)\, ds$ be the mean field over the disk of radius $r$. Then $E_\varphi(r, t) = -\frac r2\, \partial_t B_{\mathrm{av}}(r, t)$.

Fix $r_0 > 0$ and a charge $q \ne 0$. Let a particle move on the circle $r = r_0$ with azimuthal momentum $p(t)$ (relativistic, $p = \gamma m v_\varphi$, $v_\varphi \ne 0$), with $p$ continuously differentiable and obeying the tangential law $\dot p = q E_\varphi(r_0, t)$ for all $t \in [0, T]$. The circle is an orbit of the radial Lorentz-force balance at time $t$ exactly when $p(t) = -q\, r_0\, B_z(r_0, t)$. This orbit condition holds for all $t \in [0, T]$ if and only if it holds at $t = 0$ and

$$B_z(r_0, t) - B_z(r_0, 0) = \tfrac12 \big(B_{\mathrm{av}}(r_0, t) - B_{\mathrm{av}}(r_0, 0)\big) \qquad (0 \le t \le T).$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Integrate $\partial_r (r E_\varphi) = -r\,\partial_t B_z$ from $0$ to $r$, using the regularity at the axis and differentiation under the integral sign. For uniform circular motion at speed $|v_\varphi|$ the momentum turns at rate $|p v_\varphi|/r_0$, and the radial Lorentz force $q v_\varphi B_z$ supplies it exactly when $p = -q r_0 B_z$ (signs: $e_\varphi \times e_z = e_r$). Given the tangential law on all of $[0, T]$, $\dot p = q E_\varphi = -\frac{q r_0}{2}\partial_t B_{\mathrm{av}}$, so $p(t) + q r_0 B_z(r_0, t)$ has derivative $-q r_0\,\partial_t\big(\tfrac12 B_{\mathrm{av}} - B_z\big)(r_0, t)$: it is constant, and zero, exactly when the relation holds and the orbit condition holds at $t = 0$. The tangential law at a single instant would not suffice. The relation is the source's $\Delta B_{\mathrm{av}} = 2\Delta B_{\mathrm{orbit}}$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 17-3, Eqs. (17.4)–(17.12); free online edition, California Institute of Technology, [Chapter 17](https://www.feynmanlectures.caltech.edu/II_17.html).
