# Local Navier-elasticity limit and brittle fracture energy in peridynamics

As the horizon $\delta \to 0^+$, linearized state-based peridynamic equilibria converge in $L^2$ to classical Navier–Cauchy linear elasticity, while nonlinear cohesive bond-breaking peridynamic energies with finite fracture toughness converge variationally to Griffith brittle fracture energy on $SBD^2(\Omega)$ admitting crack discontinuities.

Let $d \in \{2, 3\}$, let $\Omega \subset \mathbb{R}^d$ be a bounded domain with sufficiently smooth boundary, and let $\delta > 0$.

**(1) Linearized Navier–Cauchy local limit.** Consider the linearized isotropic state-based peridynamic Navier energy $E_\delta^{\mathrm{lin}}(\mathbf{u})$ with rescaled radial influence kernel $\omega_\delta(|h|) = \delta^{-(d+2)}\omega(|h|/\delta)$, where $\omega$ is nonnegative and nonincreasing (Mengesha–Du 2015, condition (9)), normalized to classical Lamé moduli $\mu > 0$ and $d\lambda + 2\mu > 0$, subject to homogeneous Dirichlet volume constraints on $\Omega_{\mathcal{I}}$ and body force $\mathbf{b} \in L^2(\Omega; \mathbb{R}^d)$. As $\delta \to 0^+$, $E_\delta^{\mathrm{lin}}$ $\Gamma$-converges in $L^2(\Omega; \mathbb{R}^d)$ to the classical linear elastic strain energy

$$
E_0^{\mathrm{lin}}(\mathbf{u}) = \int_\Omega \Bigl(\mu |\mathcal{E}(\mathbf{u})|^2 + \frac{\lambda}{2} (\operatorname{div} \mathbf{u})^2\Bigr)\,dx \qquad (\mathbf{u} \in H^1_0(\Omega; \mathbb{R}^d)),
$$

where $\mathcal{E}(\mathbf{u})$ is the symmetric strain tensor $(\nabla \mathbf{u} + \nabla \mathbf{u}^\top)/2$, and the peridynamic minimizers $\mathbf{u}_\delta$ of the loaded energy $E_\delta^{\mathrm{lin}} - \langle \mathbf{b}, \cdot \rangle_{L^2}$ converge strongly in $L^2(\Omega; \mathbb{R}^d)$ to the unique classical Navier–Cauchy minimizer $\mathbf{u}_0 \in H^1_0(\Omega; \mathbb{R}^d)$ of $E_0^{\mathrm{lin}} - \langle \mathbf{b}, \cdot \rangle_{L^2}$.

**(2) Discontinuous displacements and Griffith fracture energy limit.** For nonlinear concave-saturated cohesive bond potentials $w_\delta(S) = \delta^{-1} f(\delta S^2)$ (with linearized bond stretch $S = \frac{y-x}{|y-x|} \cdot \frac{\mathbf{u}(y)-\mathbf{u}(x)}{|y-x|}$, $f(0) = 0$, $f'(0) > 0$, and $\lim_{r \to \infty} f(r) = f_\infty < \infty$), piecewise-smooth displacements with jump discontinuities across a rectifiable crack set $J_{\mathbf{u}}$ retain finite peridynamic energy for every $\delta > 0$. Along sequences of bounded energy as $\delta \to 0^+$, limit displacements lie in the space $SBD^2(\Omega)$ of special functions of bounded deformation and satisfy a Griffith-type fracture energy bound separating bulk elastic energy on $\Omega \setminus J_{\mathbf{u}}$ from surface fracture toughness $G_c \mathcal{H}^{d-1}(J_{\mathbf{u}})$.

## Depends on

- [State-based peridynamics and force states](state-based-peridynamics-and-force-state.md)
- [Well-posedness of linearized bond-based peridynamics](linearized-bond-based-peridynamics-well-posedness.md)
- [Bourgain–Brezis–Mironescu local limit theorem](../../../function-spaces/nonlocal-and-fractional-sobolev-spaces/bourgain-brezis-mironescu-limit-theorem.md)

## Proof depends on

- [State-based peridynamics and force states](state-based-peridynamics-and-force-state.md)
- [Well-posedness of linearized bond-based peridynamics](linearized-bond-based-peridynamics-well-posedness.md)
- [Bourgain–Brezis–Mironescu local limit theorem](../../../function-spaces/nonlocal-and-fractional-sobolev-spaces/bourgain-brezis-mironescu-limit-theorem.md)

## Expansion

A complete breakdown of this frontier node should separate the following sub-results:

1. Nonlocal Korn-type compactness in $L^2(\Omega; \mathbb{R}^d)$ for families of bounded linearized state-based peridynamic energy (Mengesha–Du 2015, Section 3).
2. $\Gamma$-liminf and recovery-sequence construction for the linearized Navier–Cauchy elastic energy $E_0^{\mathrm{lin}}$ as $\delta \to 0^+$ (Mengesha–Du 2015, Theorems 1.1 and 4.3).
3. Slicing characterization of $SBD^2(\Omega)$ and finite-energy admission of jump discontinuities in bond-breaking cohesive peridynamics (Lipton 2014, 2016).
4. Computation of the Griffith fracture toughness $G_c$ from the saturation limit $f_\infty$ and verification of the small-horizon convergence to brittle fracture.

## Sources

- [T. Mengesha and Q. Du, *On the variational limit of a class of nonlocal functionals related to peridynamics*, Nonlinearity 28(11) (2015), 3999–4035](https://doi.org/10.1088/0951-7715/28/11/3999), Theorems 1.2, 1.3, and 4.2.
- [R. Lipton, *Dynamic Brittle Fracture as a Small Horizon Limit of Peridynamics*, J. Elasticity 117(1) (2014), 21–50](https://doi.org/10.1007/s10659-013-9463-0), Sections 2–5.
- [R. Lipton, *Cohesive Dynamics and Brittle Fracture*, J. Elasticity 124(2) (2016), 143–191](https://doi.org/10.1007/s10659-015-9564-z), Theorems 1.1 and 4.1.
