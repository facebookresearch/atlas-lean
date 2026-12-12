# Constantin–E–Titi energy conservation above the Onsager 1/3 threshold

Every weak solution of the three-dimensional periodic incompressible Euler equations belonging to $L^3([0, T]; B^\alpha_{3,\infty}(\mathbb{T}^3)) \cap C([0, T]; L^2(\mathbb{T}^3))$ with $\alpha > 1/3$ conserves total kinetic energy for all $t \in [0, T)$.

**Theorem (Constantin–E–Titi).** Let $T > 0$, let $\alpha > 1/3$, and let $u \in L^3([0, T]; B^\alpha_{3,\infty}(\mathbb{T}^3; \mathbb{R}^3)) \cap C([0, T]; L^2(\mathbb{T}^3; \mathbb{R}^3))$ be a distributional weak solution of the three-dimensional incompressible Euler equations on the periodic box $\mathbb{T}^3 = [0, 1]^3$ (with $\nabla \cdot u = 0$ weakly).

We represent $u$ by its unit-periodic lift $u(t,x)$ on $\mathbb{R}^3$, integrate over $[0,1]^3$ with Lebesgue measure, and explicitly require joint almost-everywhere strong measurability on $[0,T]\times[0,1]^3$. We use the inhomogeneous finite-difference convention for Besov regularity: for some integer $m>\alpha$, the spatial $L^3$ norm and
$\sup_{0<|h|\leq1}\|\Delta_h^m u(t,\cdot)\|_{L^3}/|h|^\alpha$
have a common measurable $L^3([0,T])$ time majorant, where $\Delta_h v(x)=v(x+h)-v(x)$. Spatial $L^2$ membership holds at every time, and strong $L^2$ continuity is taken within the closed interval $[0,T]$.

The weak formulation uses smooth spatially periodic test functions with compact time support inside $(0,T)$. Weak divergence freedom means
$\int_0^T\int_{\mathbb{T}^3}u\cdot\nabla\psi\,dx\,dt=0$
for every scalar test function $\psi$. Weak momentum balance means
$\int_0^T\int_{\mathbb{T}^3}\left(u\cdot\partial_t\varphi+\sum_{i,j=1}^3u_i u_j\partial_j\varphi_i\right)\,dx\,dt=0$
for every vector test field $\varphi$ with $\nabla\cdot\varphi=0$, eliminating pressure in the solenoidal formulation.

Then the total kinetic energy

$$
E(t) := \frac{1}{2} \int_{\mathbb{T}^3} |u(t,x)|^2 \, dx
$$

is conserved: $E(t) = E(0)$ for every $t \in [0, T)$.

## Sources

- P. Constantin, W. E, and E. S. Titi, *Onsager's conjecture on the energy conservation for solutions of Euler's equation*, Commun. Math. Phys. 165(1) (1994), 207–209, Theorem, [DOI:10.1007/bf02099744](https://doi.org/10.1007/bf02099744).
