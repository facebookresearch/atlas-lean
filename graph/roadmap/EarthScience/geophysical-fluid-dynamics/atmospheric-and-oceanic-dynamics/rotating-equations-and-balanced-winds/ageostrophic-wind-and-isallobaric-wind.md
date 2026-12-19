# Ageostrophic wind decomposition and the isallobaric wind

Off the equator, the departure of frictionless isobaric flow from geostrophy is fixed by its acceleration, $\mathbf{v}_a = f^{-1}\mathbf{k}\times D\mathbf{v}/Dt$; on an $f$-plane, approximating the acceleration by the local change of the geostrophic wind gives the isallobaric wind $-f^{-2}\nabla_p(\partial\Phi/\partial t)$, directed toward lower height tendency.

Let $f(y) \ne 0$ on the domain, and let the horizontal velocity $\mathbf{v}$ and geopotential $\Phi$ on isobaric surfaces satisfy the frictionless momentum equation $D\mathbf{v}/Dt + f\mathbf{k}\times\mathbf{v} = -\nabla_p\Phi$. Define the geostrophic and ageostrophic winds by

$$
\mathbf{v}_g = \frac{1}{f}\mathbf{k}\times\nabla_p\Phi, \qquad \mathbf{v}_a = \mathbf{v} - \mathbf{v}_g.
$$

Then, exactly,

$$
\mathbf{v}_a = \frac{1}{f}\mathbf{k}\times\frac{D\mathbf{v}}{Dt}.
$$

If moreover $f = f_0$ is constant and the acceleration is approximated by $\partial\mathbf{v}_g/\partial t$ (neglecting the advective acceleration and the acceleration of $\mathbf{v}_a$), the ageostrophic wind reduces to the **isallobaric wind**

$$
\mathbf{v}_{\mathrm{isall}} = -\frac{1}{f_0^2}\nabla_p\chi, \qquad \chi = \frac{\partial\Phi}{\partial t},
$$

which points down the gradient of the height tendency, toward lower $\chi$, for either sign of $f_0$. This is not always toward falling heights: where $\chi > 0$ everywhere it blows from larger to smaller height rises. The remaining part of the approximation $\mathbf{v}_a \approx f_0^{-1}\mathbf{k}\times(\partial_t + \mathbf{v}_g\cdot\nabla_p)\mathbf{v}_g$ is the inertial-advective wind $f_0^{-1}\mathbf{k}\times(\mathbf{v}_g\cdot\nabla_p)\mathbf{v}_g$.

## Depends on

- [Off the equator, geostrophic balance determines the velocity](../../geostrophic-balance/geostrophic-velocity.md)
- [Isobaric pressure-coordinate primitive equations](isobaric-pressure-coordinate-equations.md)

## Proof depends on

- [Off the equator, geostrophic balance determines the velocity](../../geostrophic-balance/geostrophic-velocity.md)
- [Isobaric pressure-coordinate primitive equations](isobaric-pressure-coordinate-equations.md)

## Expansion

Since $\mathbf{k}\times(\mathbf{k}\times\mathbf{a}) = -\mathbf{a}$ for horizontal $\mathbf{a}$, the momentum equation reads $D\mathbf{v}/Dt = -f\mathbf{k}\times\mathbf{v}_a$; applying $\mathbf{k}\times$ gives the exact identity. With constant $f_0$, $\partial\mathbf{v}_g/\partial t = f_0^{-1}\mathbf{k}\times\nabla_p\chi$, and applying $f_0^{-1}\mathbf{k}\times$ once more gives $-f_0^{-2}\nabla_p\chi$.

## Sources

- J. E. Martin, Mid-Latitude Atmospheric Dynamics: A First Course, Wiley (2006), Section 6.1
- H. B. Bluestein, Synoptic-Dynamic Meteorology in Midlatitudes, Vol. I, Oxford University Press (1992), Section 4.2
- B. Cushman-Roisin and J.-M. Beckers, Introduction to Geophysical Fluid Dynamics, 2nd ed., Academic Press (2011), Chapter 16, [DOI:10.1016/B978-0-12-088759-0.00016-X](https://doi.org/10.1016/B978-0-12-088759-0.00016-X) (background on quasi-geostrophic dynamics)
- S. M. Rochette and P. S. Market, A primer on the ageostrophic wind, National Weather Digest 30 (2006), Sections 3 and 4a, Eqs. (18) and (21)–(26), [PDF](http://nwafiles.nwas.org/digest/papers/2006/Vol30No1/Pg17-Rochette.pdf)
