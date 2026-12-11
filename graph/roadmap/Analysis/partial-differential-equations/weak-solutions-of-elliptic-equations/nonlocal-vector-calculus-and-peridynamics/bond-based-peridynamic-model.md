# Bond-based peridynamic model

Silling's bond-based peridynamics replaces the stress divergence of classical continuum mechanics by an integral of pairwise bond forces over a horizon ball $B_\delta(x)$, allowing displacement fields with jump discontinuities such as cracks without spatial derivatives.

Let $d \in \{1, 2, 3\}$, let $\Omega \subset \mathbb{R}^d$ be a bounded open reference body with interaction collar $\Omega_{\mathcal{I}}$ of width $\delta > 0$, set $\widehat{\Omega} = \Omega \cup \Omega_{\mathcal{I}}$, let $\rho : \Omega \to (0, \infty)$ be the mass density, and let $\mathbf{u} : \widehat{\Omega} \times [0, T] \to \mathbb{R}^d$ be the displacement field. For a bond $\boldsymbol{\xi} = y - x$ with $|\boldsymbol{\xi}| \le \delta$ and relative displacement $\boldsymbol{\eta} = \mathbf{u}(y, t) - \mathbf{u}(x, t)$, let $\mathbf{f}(\boldsymbol{\eta}, \boldsymbol{\xi}) \in \mathbb{R}^d$ be the pairwise force function (force per unit volume squared).

**(1) Bond-based equation of motion.** For $x \in \Omega$ and $t \in (0, T)$,

$$
\rho(x)\,\ddot{\mathbf{u}}(x, t) = \int_{B_\delta(x) \cap \widehat{\Omega}} \mathbf{f}\bigl(\mathbf{u}(y, t) - \mathbf{u}(x, t),\, y - x\bigr)\,dy + \mathbf{b}(x, t),
$$

where $\mathbf{b}$ is the prescribed body force density. Conservation of linear and angular momentum hold identically when $\mathbf{f}$ obeys Newton's third law and central-force alignment:

$$
\mathbf{f}(-\boldsymbol{\eta}, -\boldsymbol{\xi}) = -\mathbf{f}(\boldsymbol{\eta}, \boldsymbol{\xi}), \qquad (\boldsymbol{\xi} + \boldsymbol{\eta}) \times \mathbf{f}(\boldsymbol{\eta}, \boldsymbol{\xi}) = \mathbf{0}.
$$

**(2) Microelastic and prototype microelastic brittle (PMB) materials.** A bond-based material is microelastic if $\mathbf{f} = \nabla_{\boldsymbol{\eta}} w$ for a scalar pairwise micropotential $w(\boldsymbol{\eta}, \boldsymbol{\xi})$. Defining the scalar bond stretch

$$
s(\boldsymbol{\eta}, \boldsymbol{\xi}) = \frac{|\boldsymbol{\xi} + \boldsymbol{\eta}| - |\boldsymbol{\xi}|}{|\boldsymbol{\xi}|} \qquad (\boldsymbol{\xi} \neq \mathbf{0}),
$$

the prototype microelastic brittle (PMB) law (Silling–Askari 2005) sets

$$
\mathbf{f}(\boldsymbol{\eta}, \boldsymbol{\xi}) = c_{\delta}\, s \,\mu_{\mathrm{fail}}\, \frac{\boldsymbol{\xi} + \boldsymbol{\eta}}{|\boldsymbol{\xi} + \boldsymbol{\eta}|} \qquad (\boldsymbol{\xi} + \boldsymbol{\eta} \neq \mathbf{0}),
$$

where the history-dependent failure factor $\mu_{\mathrm{fail}} \in \{0, 1\}$ irreversibly drops to $0$ once $s$ exceeds a critical stretch $s_0 > 0$.

**(3) Linearized bond-based Navier operator and Poisson ratio restriction.** Linearizing a homogeneous isotropic microelastic law whose bonds carry no force in the reference configuration ($\mathbf{f}(\mathbf{0}, \boldsymbol{\xi}) = \mathbf{0}$) about $\boldsymbol{\eta} = \mathbf{0}$ yields

$$
\mathcal{L}_\delta^{\mathrm{PD}} \mathbf{u}(x) = \int_{B_\delta(x) \cap \widehat{\Omega}} \lambda_\delta(|y - x|)\,\frac{(y - x) \otimes (y - x)}{|y - x|^2}\bigl(\mathbf{u}(y) - \mathbf{u}(x)\bigr)\,dy,
$$

whose small-horizon isotropic elastic limit in three dimensions obeys Cauchy's relation $\lambda = \mu$, fixing the Poisson ratio to $\nu = 1/4$ (Silling 2000, Section 5; and $\nu = 1/3$ in two-dimensional plane stress, Du 2019, Section 6.1).

## Depends on

- [Nonlocal divergence and gradient operators](nonlocal-divergence-and-gradient-operators.md)

## Proof depends on

None.

## Sources

- [S. A. Silling, *Reformulation of elasticity theory for discontinuities and long-range forces*, J. Mech. Phys. Solids 48(1) (2000), 175–209](https://doi.org/10.1016/s0022-5096(99)00029-0), Sections 2, 3, and 5.
- [S. A. Silling and E. Askari, *A meshfree method based on the peridynamic model of solid mechanics*, Computers & Structures 83(17–18) (2005), 1526–1535](https://doi.org/10.1016/j.compstruc.2004.11.026), Section 2.
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapter 6, Section 6.1.
