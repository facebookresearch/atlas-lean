# Snell's law and the Fresnel equations for perpendicular polarization

A plane wave crossing a flat boundary between two transparent nonmagnetic media keeps its frequency and tangential wavevector, which gives Snell's law, and for an electric field perpendicular to the plane of incidence the reflected and transmitted amplitudes follow from continuity of the tangential fields.

Let the region `$x < 0$` be filled with a lossless nonmagnetic medium of real index `$n_1 > 0$` and `$x > 0$` with one of index `$n_2 > 0$` (`$\mu = \mu_0$`, `$\epsilon = n^2\epsilon_0$`, `$\sigma = 0$`). Let `$\omega > 0$` and `$0 \le \theta_i < \pi/2$`, take `$c > 0$` and the frequencies `$\omega', \omega''$` and wavevector components `$k_x', k_y', k_x'', k_y''$` real, and consider fields with electric vector along `$e_z$`:

$$E = \begin{cases} \big(E_0\, e^{i(\omega t - k_x x - k_y y)} + E_0'\, e^{i(\omega' t - k_x' x - k_y' y)}\big)\, e_z & (x < 0), \\ E_0''\, e^{i(\omega'' t - k_x'' x - k_y'' y)}\, e_z & (x > 0), \end{cases}$$

with `$E_0 \ne 0$`, `$k_x = \frac{\omega n_1}{c}\cos\theta_i$`, `$k_y = \frac{\omega n_1}{c}\sin\theta_i$`, each exponential a plane-wave solution of the source-free Maxwell equations of its medium (`$|k|^2 = \omega^2 n^2/c^2$`, `$B = k\times E/\omega$`), the reflected wave travelling away from the boundary (`$k_x' \le 0$`), and the tangential components of `$E$` and `$B$` continuous across `$x = 0$` for all `$y$` and `$t$`. If `$n_1 \ne n_2$`, then `$E_0' \ne 0$`, `$\omega' = \omega'' = \omega$`, `$k_y' = k_y'' = k_y$` and `$k_x' = -k_x$`. If `$n_1 = n_2$`, there is no reflected wave, `$E_0' = 0$` (so `$\omega'$` and `$k'$` are unconstrained), and the transmitted wave continues the incident one: `$E_0'' = E_0$`, `$\omega'' = \omega$` and `$(k_x'', k_y'') = (k_x, k_y)$`. If `$n_1 \sin\theta_i < n_2$`, define `$\theta_t \in [0, \pi/2)$` by Snell's law

$$n_2 \sin\theta_t = n_1 \sin\theta_i,$$

and take the transmitted wave outgoing, `$k_x'' = \frac{\omega n_2}{c}\cos\theta_t$`. Then

$$\frac{E_0'}{E_0} = \frac{n_1\cos\theta_i - n_2\cos\theta_t}{n_1\cos\theta_i + n_2\cos\theta_t}, \qquad \frac{E_0''}{E_0} = \frac{2 n_1\cos\theta_i}{n_1\cos\theta_i + n_2\cos\theta_t},$$

and, for `$0 < \theta_i$`, `$E_0'/E_0 = -\sin(\theta_i - \theta_t)/\sin(\theta_i + \theta_t)$`; at `$\theta_i = 0$` this quotient form is `$0/0$` and the first formula gives `$(n_1 - n_2)/(n_1 + n_2)$`, so the reflected fraction of intensity at normal incidence is `$\big((n_1 - n_2)/(n_1 + n_2)\big)^2$`. Energy is conserved across the boundary:

$$\Big|\frac{E_0'}{E_0}\Big|^2 + \frac{n_2\cos\theta_t}{n_1\cos\theta_i}\Big|\frac{E_0''}{E_0}\Big|^2 = 1 .$$

## Expansion

Continuity for all $y, t$ of a sum of exponentials matches the terms with equal frequencies and equal $k_y$ (linear independence of distinct exponentials); the transmitted term must match the incident one, since $E_0 \ne 0$. A reflected term with $E_0' \ne 0$ must then share them too. If $E_0' = 0$, matching the incident and transmitted terms in both continuity conditions forces $k_x'' = k_x$, hence $n_2^2 - n_1^2\sin^2\theta_i = n_1^2\cos^2\theta_i$, that is $n_1 = n_2$; so for $n_1 \ne n_2$ the reflected amplitude is nonzero. The dispersion relation then gives $k_x'^2 = k_x^2$ and the outgoing choice $k_x' = -k_x$; for the transmitted wave $k_x''^2 = \frac{\omega^2}{c^2}(n_2^2 - n_1^2\sin^2\theta_i)$. Continuity of $E_z$ gives $E_0 + E_0' = E_0''$, and continuity of $B_y = -k_x E_z/\omega$ gives $k_x E_0 + k_x' E_0' = k_x'' E_0''$; solve this linear system. The energy identity is $r^2 + (b/a)t^2 = 1$ for $a = n_1\cos\theta_i$, $b = n_2\cos\theta_t$; it equates normal components of the time-averaged Poynting flux.

Statement prerequisites:

- [Maxwell's equations in a homogeneous linear medium](../../waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

Proof prerequisites:

- [Maxwell's equations in a homogeneous linear medium](../../waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 33-3 and Section 33-4, Eqs. (33.32)–(33.57); free online edition, California Institute of Technology, [Chapter 33](https://www.feynmanlectures.caltech.edu/II_33.html).
