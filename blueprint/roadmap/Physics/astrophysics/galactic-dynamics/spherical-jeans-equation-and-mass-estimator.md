# The spherical Jeans equation and the mass estimator

For a steady, non-rotating, spherically symmetric collisionless tracer population, the Jeans equation $d(\nu\sigma_r^2)/dr + 2\beta\nu\sigma_r^2/r = -\nu\, d\Phi/dr$ expresses the enclosed mass through the tracer density, radial dispersion and anisotropy.

Let $\Phi$ be a spherically symmetric potential, continuously differentiable on $(0, \infty)$, and let $f(x, v) \ge 0$ be a time-independent solution of the collisionless Boltzmann equation $v\cdot\nabla_x f - \nabla\Phi\cdot\nabla_v f = 0$ that is invariant under rotations, even under $v \mapsto -v$ in the tangential directions (no rotation), continuously differentiable, and decays in $v$ fast enough that its moments up to second order converge and may be differentiated under the integral. Let $\nu(r) = \int f\, d^3v > 0$, $\sigma_r^2 = \overline{v_r^2}$, $\sigma_\theta^2 = \overline{v_\theta^2}$, $\sigma_\varphi^2 = \overline{v_\varphi^2}$ be its density and second moments, with $\sigma_r > 0$, and $\beta = 1 - (\sigma_\theta^2 + \sigma_\varphi^2)/(2\sigma_r^2)$ the anisotropy. Then on $(0, \infty)$

$$\frac{d(\nu\sigma_r^2)}{dr} + \frac{2\beta}{r}\,\nu\sigma_r^2 = -\nu\,\frac{d\Phi}{dr},$$

and if $\Phi$ is the potential of a spherical density with enclosed mass $M(<r)$,

$$M(<r) = -\frac{r\,\sigma_r^2}{G}\Big(\frac{d\ln\nu}{d\ln r} + \frac{d\ln\sigma_r^2}{d\ln r} + 2\beta\Big).$$

Since $\beta(r)$ enters linearly, the same $\nu$ and $\sigma_r$ are consistent with different masses for different anisotropy profiles (the mass–anisotropy degeneracy).

## Depends on

- [Gravitational field and circular velocity of a spherical mass distribution](circular-velocity-of-a-spherical-mass-distribution.md)

## Proof depends on

- [Gravitational field and circular velocity of a spherical mass distribution](circular-velocity-of-a-spherical-mass-distribution.md)

## Expansion

A good expansion adds two pages: (1) the collisionless Boltzmann equation for the phase-space density of a system of stars moving in a smooth potential, stated as a transport equation along the Hamiltonian flow; (2) the general Jeans equations, its velocity moments, $\partial_t\nu + \nabla\cdot(\nu\bar v) = 0$ and $\partial_t(\nu\bar v_j) + \partial_i(\nu\overline{v_iv_j}) = -\nu\,\partial_j\Phi$, obtained by integrating against $1$ and $v_j$ and dropping boundary terms in $v$. The spherical form then follows by writing the second equation in spherical coordinates, using that the mixed moments $\overline{v_rv_\theta}$, $\overline{v_rv_\varphi}$ vanish by symmetry and that $\bar v = 0$; the mass formula uses $d\Phi/dr = G M(<r)/r^2$.

## Sources

- J. Bovy, *Dynamics and Astrophysics of Galaxies*, open online textbook, [Section 5.4.2](https://galaxiesbook.org/chapters/I-04.-Equilibria-of-Collisionless-Stellar-Systems_4-The-Jeans-equations.html) (the spherical Jeans equation and the anisotropy parameter; the general Jeans equations are in Section 5.4.1).
