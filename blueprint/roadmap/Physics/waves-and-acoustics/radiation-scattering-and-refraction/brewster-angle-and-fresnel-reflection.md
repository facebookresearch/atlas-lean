# Brewster's angle and Fresnel reflection

At a boundary between lossless nonmagnetic dielectrics of indices $n_1\ne n_2$, the reflected amplitude for light polarized in the plane of incidence vanishes exactly at Brewster's angle $\tan\theta_B = n_2/n_1$, where reflected and refracted rays are perpendicular; the other polarization is always partly reflected.

Let $n_1,n_2>0$, $n_1\ne n_2$, incidence angle $\theta_1\in[0,\pi/2)$, and refraction angle $\theta_2\in[0,\pi/2)$ with $n_1\sin\theta_1 = n_2\sin\theta_2$ (assume $n_1\sin\theta_1<n_2$, which always holds when $n_1<n_2$, so there is no total internal reflection). The Fresnel amplitude reflection coefficients are

$$r_s = \frac{n_1\cos\theta_1-n_2\cos\theta_2}{n_1\cos\theta_1+n_2\cos\theta_2},\qquad r_p = \frac{n_2\cos\theta_1-n_1\cos\theta_2}{n_2\cos\theta_1+n_1\cos\theta_2}.$$

Then $r_s\ne0$ for every such $\theta_1$; and $r_p = 0$ iff $\tan\theta_1 = n_2/n_1$ iff $\theta_1+\theta_2 = \pi/2$. At normal incidence the reflectance is $((n_1-n_2)/(n_1+n_2))^2$ for both polarizations. (Sign conventions for $r_p$ differ between texts; the zero set does not.)

## Depends on

None.

## Proof depends on

- [Snell's law from stationary travel time](../../../EarthScience/solid-earth-geophysics/seismic-travel-times-and-snell-s-law/snell-from-stationary.md)

## Expansion

If $r_p = 0$ then $n_2\cos\theta_1 = n_1\cos\theta_2$; dividing Snell's law by this gives $\sin2\theta_1 = \sin2\theta_2$, so $\theta_1 = \theta_2$ (impossible for $n_1\ne n_2$ unless $\theta_1 = 0$, where $r_p\ne0$) or $\theta_1+\theta_2 = \pi/2$, whence $\tan\theta_1 = n_2/n_1$; the converse is direct. If $r_s = 0$, squaring and adding the two relations gives $n_1^2 = n_2^2$. In the dipole picture the reflected wave is radiated by dipoles induced along the refracted field, which radiate nothing along their axis when the rays are perpendicular.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 33-6: [Chapter 33](https://www.feynmanlectures.caltech.edu/I_33.html).
- L. Lundström, P. Jansson and J. Larsson, *Formulas and theory for SK2300 Optical Physics*, course summary, KTH Royal Institute of Technology (2 September 2014), Session 2, "Fresnels equations" ($r_\parallel = \tan(\theta_i-\theta_t)/\tan(\theta_i+\theta_t)$, which by Snell's law equals the $r_p$ above, and $r_\perp = -\sin(\theta_i-\theta_t)/\sin(\theta_i+\theta_t)$), and Session 5, "Polarization" (at Brewster's angle $\theta_r+\theta_t = 90^\circ$ and $\tan\theta_p = n_t/n_i$): [summary (PDF)](https://www.kth.se/social/upload/54060bdbf276547e2ec292ba/SK2300%20Summary.pdf).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 33-4, Eqs. (33.51), (33.53) and (33.55) (the reflection amplitudes for general real indices $n_1$, $n_2$, in terms of $k_x = \omega n_1\cos\theta_1/c$ and $k_x'' = \omega n_2\cos\theta_2/c$): [Chapter 33](https://www.feynmanlectures.caltech.edu/II_33.html).
