# Total internal reflection

A wave in a denser medium meeting a less dense one beyond the critical angle $\theta_c$, where $n_1\sin\theta_c = n_2$, is reflected with unit amplitude, and the field beyond the boundary decays exponentially with depth.

Take the setting of the Fresnel equations for perpendicular polarization with $n_1 > n_2 > 0$ and $\sin\theta_i > n_2/n_1$. Then the matching conditions force

$$k_x''^2 = \frac{\omega^2}{c^2}\big(n_2^2 - n_1^2\sin^2\theta_i\big) < 0 ,$$

and the only transmitted field bounded on $x > 0$ has $k_x'' = -i\kappa$ with

$$\kappa = \frac{\omega}{c}\sqrt{n_1^2\sin^2\theta_i - n_2^2} > 0, \qquad E_t = E_0''\, e^{-\kappa x}\, e^{i(\omega t - k_y y)}\, e_z .$$

The reflection coefficient is

$$\frac{E_0'}{E_0} = \frac{k_x + i\kappa}{k_x - i\kappa}, \qquad \Big|\frac{E_0'}{E_0}\Big| = 1, \qquad \frac{E_0''}{E_0} = \frac{2k_x}{k_x - i\kappa} \ne 0,$$

so all incident intensity is reflected, with a phase shift; the evanescent wave carries no time-averaged energy flux across the boundary. At the critical angle itself, which the hypothesis excludes, $\kappa = 0$ and the transmitted wave runs along the boundary.

## Depends on

- [Snell's law and the Fresnel equations for perpendicular polarization](fresnel-equations-for-perpendicular-polarization.md)

## Proof depends on

- [Snell's law and the Fresnel equations for perpendicular polarization](fresnel-equations-for-perpendicular-polarization.md)

## Expansion

The frequency and $k_y$ matching do not depend on $\theta_t$ being real. With $k_x''$ imaginary, the two roots are $\pm i\kappa$; with the convention $e^{i(\omega t - k_x'' x)}$, the root $-i\kappa$ gives $e^{-\kappa x}$. The two continuity equations of the Fresnel page then give $E_0' = \frac{k_x - k_x''}{k_x + k_x''}E_0$, a quotient of complex conjugates. The time-averaged $x$-component of the Poynting vector of the transmitted field is proportional to $\operatorname{Re}(k_x'')|E_0''|^2 = 0$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 33-6, Eq. (33.59), and Section 33-4, Eqs. (33.51)–(33.52); free online edition, California Institute of Technology, [Chapter 33](https://www.feynmanlectures.caltech.edu/II_33.html).
