# Vortex-charge decomposition and Coulomb-gas duality of the 2D Villain model

Poisson summation and discrete Hodge decomposition factor the 2D Villain partition function exactly into a massless Gaussian spin wave times a 2D lattice Coulomb gas of integer topological vortex charges.

Let $\Lambda \Subset \mathbb{Z}^2$ be a simply connected finite box with dual plaquette set $\Lambda^*$ and exterior boundary plaquette $p_{\mathrm{ext}} \notin \Lambda^*$, and fix $\beta > 0$. By Poisson summation, the Villain bond kernel expands as

$$
w_\beta^{\mathrm{V}}(\phi) = (2\pi\beta)^{-1/2} \sum_{n \in \mathbb{Z}} \exp\Big(-\frac{n^2}{2\beta} + i n \phi\Big).
$$

**Theorem (José–Kadanoff–Kirkpatrick–Nelson, 1977; Fröhlich–Spencer, 1981).**

1. (Dual integer-valued height representation.) With free boundary conditions on $\Lambda$, integrating over the angles $\theta_x \in (-\pi, \pi]$ constrains the integer bond currents $n_e \in \mathbb{Z}$ to be divergence-free ($d^* n = 0$ on $\Lambda$ with zero flux out of $\Lambda$), so $n = \star d h$ for a unique integer-valued dual height field $h : \Lambda^* \cup \{p_{\mathrm{ext}}\} \to \mathbb{Z}$ pinned to $h(p_{\mathrm{ext}}) = 0$ (the discrete Gaussian solid-on-solid model with Dirichlet boundary condition at inverse temperature $\beta^{-1}$):

$$
Z_\Lambda^{\mathrm{V}}(\beta) = C_{\Lambda,\beta} \sum_{\substack{h : \Lambda^* \to \mathbb{Z} \\ h|_{p_{\mathrm{ext}}} = 0}} \exp\Big(-\frac{1}{2\beta} \sum_{e^*} (d h_{e^*})^2\Big).
$$

2. (Spin-wave and Coulomb-gas factorization.) Applying Poisson summation once more to the pinned height variables $h(p) \in \mathbb{Z}$ ($p \in \Lambda^*$) decomposes $Z_\Lambda^{\mathrm{V}}(\beta)$ into the free massless Gaussian spin-wave partition function

$$
Z_\Lambda^{\mathrm{SW}}(\beta) = C_{\Lambda,\beta} \int_{\mathbb{R}^{\Lambda^*}} \exp\Big(-\frac{1}{2\beta} \sum_{e^*} (d\psi_{e^*})^2\Big)\, d\psi
$$

(with $\psi(p_{\mathrm{ext}}) = 0$) times the 2D integer-charge lattice Coulomb gas of vortex charges $q : \Lambda^* \to \mathbb{Z}$:

$$
Z_\Lambda^{\mathrm{V}}(\beta) = Z_\Lambda^{\mathrm{SW}}(\beta) \sum_{q : \Lambda^* \to \mathbb{Z}} \exp\Big(-2\pi^2 \beta \sum_{p, p' \in \Lambda^*} q_p\, G_{\Lambda^*}(p, p')\, q_{p'}\Big),
$$

where $G_{\Lambda^*}$ is the Dirichlet Green's function of the discrete 2D Laplacian on $\Lambda^*$ (with $G_{\Lambda^*} = 0$ at $p_{\mathrm{ext}}$). (Equivalently, on a periodic torus $\mathbb{T}_L^2$, quotienting $h$ by constant shifts restricts the dual sum to neutral charge configurations $\sum_{p} q_p = 0$ interacting via the zero-mode-projected Laplacian pseudo-inverse.) Because $G_{\Lambda^*}(p, p')$ grows logarithmically as $(2\pi)^{-1}\log(L / (1 + \|p - p'\|_2))$, an isolated unit vortex costs energy $\pi \beta \log L$ and binds vortex–antivortex pairs at large $\beta$.

## Depends on

- [Planar XY and Villain models on Z^2](planar-xy-and-villain-models.md): 2D Villain model partition function and periodized Gaussian bond weight

## Proof depends on

- [Planar XY and Villain models on Z^2](planar-xy-and-villain-models.md): Poisson summation formula for the periodized Gaussian $w_\beta^{\mathrm{V}}$

## Sources

- J. V. José, L. P. Kadanoff, S. Kirkpatrick, and D. R. Nelson, "Renormalization, vortices, and symmetry-breaking perturbations in the two-dimensional planar model", *Physical Review B* 16 (1977), 1217–1241, §II, [doi:10.1103/PhysRevB.16.1217](https://doi.org/10.1103/PhysRevB.16.1217).
- J. Fröhlich and T. Spencer, "The Kosterlitz–Thouless transition in two-dimensional abelian spin systems and the Coulomb gas", *Communications in Mathematical Physics* 81 (1981), 527–602, §2, [doi:10.1007/BF01208273](https://doi.org/10.1007/BF01208273).
