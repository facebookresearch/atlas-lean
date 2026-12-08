# State-based peridynamics and force states

State-based peridynamics generalizes bond-based peridynamics by assigning to each material point $x$ a force vector state $\underline{\mathbf{T}}[x]$ depending on the collective deformation state $\underline{\mathbf{Y}}[x]$ of all bonds in the horizon neighborhood $B_\delta(x)$, removing the fixed Poisson ratio restriction.

Let $d \in \{2, 3\}$, let $\Omega \subset \mathbb{R}^d$ be a bounded reference body with interaction collar $\Omega_{\mathcal{I}}$ of width $\delta > 0$, set $\widehat{\Omega} = \Omega \cup \Omega_{\mathcal{I}}$, let $\rho : \Omega \to (0, \infty)$ be the mass density, and let $\mathcal{H}_\delta = B_\delta(\mathbf{0}) \subset \mathbb{R}^d$ be the relative bond family.

**(1) Vector states and deformation state.** A vector state at $x \in \widehat{\Omega}$ is a measurable mapping $\underline{\mathbf{A}}[x] : \mathcal{H}_\delta \to \mathbb{R}^d$, written $\underline{\mathbf{A}}[x]\langle \boldsymbol{\xi} \rangle$ for its value on bond $\boldsymbol{\xi} = y - x$. Given a deformation map $\mathbf{y}(x, t) = x + \mathbf{u}(x, t)$, the reference position state and deformation vector state are

$$
\underline{\mathbf{X}}[x]\langle \boldsymbol{\xi} \rangle = \boldsymbol{\xi}, \qquad \underline{\mathbf{Y}}[x, t]\langle \boldsymbol{\xi} \rangle = \mathbf{y}(x + \boldsymbol{\xi}, t) - \mathbf{y}(x, t) = \boldsymbol{\xi} + \mathbf{u}(x + \boldsymbol{\xi}, t) - \mathbf{u}(x, t).
$$

**(2) State-based equation of motion.** A constitutive law assigns a force vector state $\underline{\mathbf{T}}[x, t]$ from $\underline{\mathbf{Y}}[x, t]$, and the balance of linear momentum for $x \in \Omega$ is

$$
\rho(x)\,\ddot{\mathbf{u}}(x, t) = \int_{(x + \mathcal{H}_\delta) \cap \widehat{\Omega}} \Bigl( \underline{\mathbf{T}}[x, t]\langle y - x \rangle - \underline{\mathbf{T}}[y, t]\langle x - y \rangle \Bigr)\,dy + \mathbf{b}(x, t).
$$

Because the integrand is antisymmetric under exchanging $x$ and $y$, global balance of linear momentum holds for every constitutive law; balance of angular momentum holds if

$$
\int_{\mathcal{H}_\delta} \underline{\mathbf{Y}}[x, t]\langle \boldsymbol{\xi} \rangle \times \underline{\mathbf{T}}[x, t]\langle \boldsymbol{\xi} \rangle\,d\boldsymbol{\xi} = \mathbf{0},
$$

which is automatically satisfied by ordinary state-based materials where $\underline{\mathbf{T}}[x]\langle \boldsymbol{\xi} \rangle$ is parallel to $\underline{\mathbf{Y}}[x]\langle \boldsymbol{\xi} \rangle$.

**(3) Elastic states and linearized Navier peridynamics.** An elastic state-based material derives from a Fréchet-differentiable strain-energy density $W(\underline{\mathbf{Y}})$ via $\underline{\mathbf{T}} = \nabla W(\underline{\mathbf{Y}})$. Decomposing the linearized bond extension into isotropic dilatation $\theta(x)$ and deviatoric extension $\underline{e}^d[x]$ produces the linearized ordinary state-based Navier operator with two independent Lamé parameters $(\lambda, \mu)$ ($\mu > 0$, $d\lambda + 2\mu > 0$), admitting any isotropic Poisson ratio $\nu \in (-1, 1/2)$ in three dimensions.

## Depends on

- [Bond-based peridynamic model](bond-based-peridynamic-model.md)
- [Nonlocal divergence and gradient operators](nonlocal-divergence-and-gradient-operators.md)

## Proof depends on

None.

## Sources

- [S. A. Silling, M. Epton, O. Weckner, J. Xu and E. Askari, *Peridynamic States and Constitutive Modeling*, J. Elasticity 88(2) (2007), 151–184](https://doi.org/10.1007/s10659-007-9125-1), Sections 3, 4, 6, and 8.
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapter 6, Section 6.1.
