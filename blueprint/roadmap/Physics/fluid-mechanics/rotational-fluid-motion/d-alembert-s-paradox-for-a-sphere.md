# D'Alembert's paradox for a sphere

The steady irrotational flow of an ideal incompressible fluid past a sphere exerts no net force on the sphere: its surface pressure is the same on the front and back halves.

Let $R > 0$, $U > 0$, $\rho > 0$ and $P_\infty \in \mathbb R$. Use spherical coordinates $(r, \theta, \varphi)$ with polar axis $e_z$, so $z = r\cos\theta$, and let $D = \{x \in \mathbb R^3 : |x| > R\}$. Put

$$\phi = U\Big(r + \frac{R^3}{2r^2}\Big)\cos\theta, \qquad v = \nabla\phi, \qquad p = P_\infty + \tfrac12\rho U^2 - \tfrac12\rho|v|^2 \qquad \text{on } D .$$

Then:

1. $v$ and $p$ are smooth on a neighbourhood of $\overline D$, with $\nabla\cdot v = 0$ and $\nabla\times v = 0$, and $(v, p)$ solves the steady Euler equations $\rho(v\cdot\nabla)v = -\nabla p$ on $D$ without body force.

2. In components, $v_r = U(1 - R^3/r^3)\cos\theta$ and $v_\theta = -U(1 + R^3/(2r^3))\sin\theta$. In particular $v\cdot e_r = 0$ on the sphere $r = R$, and $v \to U e_z$, $p \to P_\infty$ as $r \to \infty$.

3. On the sphere the speed is $\tfrac32 U|\sin\theta|$ and the pressure is

    $$p(R, \theta) = P_\infty + \tfrac12\rho U^2\Big(1 - \tfrac94\sin^2\theta\Big),$$

    which takes the same value at $\theta$ and $\pi - \theta$.

4. The total pressure force on the sphere vanishes: $-\int_{|x| = R} p\,n\,dA = 0$, where $n = x/R$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The potential is the uniform-stream potential $Uz$ plus the axial dipole $UR^3\cos\theta/(2r^2)$, both harmonic away from the origin, and the dipole strength is the one that makes the radial velocity vanish on $r = R$. For an irrotational field, $(v\cdot\nabla)v = \nabla(\tfrac12|v|^2)$, so the stated pressure balances the Euler equation, which is Bernoulli's principle with a single constant throughout the flow. The pressure depends on $\theta$ only through $\sin^2\theta$, so the axial components of the force from the front and rear hemispheres cancel, and the transverse components vanish by axial symmetry. Observed bodies in a stream do experience drag: the resolution lies in the no-slip condition and the boundary layer of a viscous fluid, which this flow ignores, as [Existence and uniqueness of the Blasius solution](../laminar-boundary-layers/existence-and-uniqueness-of-the-blasius-solution.md) and [Stokes flow past a sphere](../stokes-settling-velocity/stokes-flow-past-a-sphere.md) illustrate.

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 2.3.2, "Flow Around a Sphere", Eqs. (2.27)–(2.30), and Section 2.3.3, "D'Alembert's Paradox", Eq. (2.31), pp. 34–39; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf). Published as D. Tong, *Fluid Mechanics*, Lectures on Theoretical Physics, Volume 4, Cambridge University Press.
