# Stokes flow past a sphere

At vanishing Reynolds number, the steady flow of a viscous incompressible fluid past a fixed sphere has an explicit solution, and the force it exerts on the sphere is Stokes' drag $6\pi\mu RU$, directed along the oncoming stream.

Let $R > 0$, $\mu > 0$, $P_\infty \in \mathbb R$ and $U \in \mathbb R^3$. On $D = \{x \in \mathbb R^3 : |x| > R\}$, with $r = |x|$, put

$$u(x) = U - \frac{3R}{4r}\Big(U + \frac{(U\cdot x)\,x}{r^2}\Big) - \frac{R^3}{4r^3}\Big(U - \frac{3(U\cdot x)\,x}{r^2}\Big), \qquad p(x) = P_\infty - \frac{3\mu R}{2}\,\frac{U\cdot x}{r^3} .$$

Then:

1. $u$ and $p$ are smooth on $\mathbb R^3\setminus\{0\}$ and solve the steady Stokes equations $\mu\Delta u = \nabla p$, $\nabla\cdot u = 0$ on $D$.

2. $u = 0$ on the sphere $r = R$ (no slip), and $u \to U$, $p \to P_\infty$ as $r \to \infty$.

3. With the Newtonian stress $\sigma = -pI + \mu(\nabla u + \nabla u^{\mathsf T})$ and the unit normal $n = x/R$ pointing from the sphere into the fluid, the traction on the sphere is uniform up to the ambient pressure:

    $$\sigma n = -P_\infty n + \frac{3\mu}{2R}\,U \qquad \text{on } r = R .$$

4. The total force of the fluid on the sphere is

    $$F = \int_{|x| = R}\sigma n\,dA = 6\pi\mu R\,U .$$

## Depends on

None.

## Proof depends on

None.

## Expansion

The field is the uniform stream plus a Stokeslet, the flow of a point force, with strength fixed by $-\tfrac{3R}{4}$, plus a potential dipole with strength $-\tfrac{R^3}{4}$. Each term solves the Stokes equations: the Stokeslet carries the pressure $p - P_\infty$, while the dipole is the gradient of a harmonic function and needs no pressure. On $r = R$ the two corrections cancel the stream exactly, which is how the strengths are chosen. On the sphere the nonambient pressure traction $-(p-P_\infty)n = \tfrac{3\mu}{2R^3}(U\cdot x)\,x$ cancels the normal part of the viscous traction, leaving the constant vector $\tfrac{3\mu}{2R}U$; multiplying by the area $4\pi R^2$ gives the drag. Balancing this drag against the buoyant weight of a sphere gives the settling velocity of [Stokes force balance gives the terminal settling velocity](terminal-velocity.md). By [Helmholtz's minimum-dissipation theorem for Stokes flow](helmholtz-minimum-dissipation-theorem.md), in a bounded region a Stokes flow is determined by its boundary velocity. Stokes flow neglects inertia: it describes the flow when the Reynolds number $\rho|U|R/\mu$ is small.

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 3.4, "Stokes Flow", Section 3.4.1, "Flow Around a Sphere", Eqs. (3.26)–(3.27), and the stress tensor (3.5), pp. 77–83; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf). Published as D. Tong, *Fluid Mechanics*, Lectures on Theoretical Physics, Volume 4, Cambridge University Press.
