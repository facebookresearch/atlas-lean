# Well-posedness of linearized bond-based peridynamics

The linearized bond-based peridynamic Navier equilibrium system $-\mathcal{L}_\delta^{\mathrm{PD}} \mathbf{u} = \mathbf{b}$ with homogeneous volume constraints on $\Omega_{\mathcal{I}}$ satisfies a nonlocal Korn-type coercivity inequality and admits a unique weak solution in the projected-stretch Hilbert space $\mathcal{S}_{\delta, c}(\Omega \cup \Omega_{\mathcal{I}})$.

Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a bounded connected open domain, let $\delta > 0$, and let $\widehat{\Omega} = \Omega \cup \Omega_{\mathcal{I}}$. Let $\lambda_\delta(|h|) \ge 0$ be a measurable radial micromodulus supported on $[0, \delta]$ such that

$$
0 < \int_{B_\delta(0)} \min\bigl(1, |h|^2\bigr)\,\lambda_\delta(|h|)\,dh < \infty
$$

and there exist $\varepsilon \in (0, \delta]$ and $c_0 > 0$ with $\lambda_\delta(r) \ge c_0$ for a.e. $r \in (0, \varepsilon)$ (in particular covering both integrable kernels and fractional-type kernels $\lambda_\delta(|h|) \asymp |h|^{-(d+2s)}$ with $s \in (0, 1)$). Define the projected-stretch bilinear form

$$
\mathcal{B}_\delta^{\mathrm{PD}}(\mathbf{u}, \mathbf{v}) = \frac{1}{2} \int_{\widehat{\Omega}} \int_{\widehat{\Omega}} \lambda_\delta(|y - x|)\,\left(\frac{y - x}{|y - x|} \cdot \bigl(\mathbf{u}(y) - \mathbf{u}(x)\bigr)\right) \left(\frac{y - x}{|y - x|} \cdot \bigl(\mathbf{v}(y) - \mathbf{v}(x)\bigr)\right)\,dy\,dx,
$$

the energy seminorm $|\mathbf{u}|_{\mathcal{S}_\delta}$ (with square $\mathcal{B}_\delta^{\mathrm{PD}}(\mathbf{u}, \mathbf{u})$), and the constrained Hilbert space

$$
\mathcal{S}_{\delta, c}(\widehat{\Omega}) = \bigl\{\mathbf{u} \in L^2(\widehat{\Omega}; \mathbb{R}^d) : |\mathbf{u}|_{\mathcal{S}_\delta} < \infty,\ \mathbf{u} = \mathbf{0} \text{ a.e. on } \Omega_{\mathcal{I}}\bigr\}.
$$

**(1) Nonlocal Korn–Poincaré inequality.** There exists $C_\delta > 0$ such that for every $\mathbf{u} \in \mathcal{S}_{\delta, c}(\widehat{\Omega})$,

$$
\|\mathbf{u}\|_{L^2(\Omega; \mathbb{R}^d)} \le C_\delta \,|\mathbf{u}|_{\mathcal{S}_\delta}.
$$

Under standard horizon rescaling $\lambda_\delta(|h|) = \delta^{-(d+2)}\lambda(|h|/\delta)$, the constant $C$ can be chosen independent of $\delta \in (0, \delta_0]$.

**(2) Weak well-posedness.** For every $\mathbf{b} \in \mathcal{S}_{\delta, c}(\widehat{\Omega})^*$ (in particular, every $\mathbf{b} \in L^2(\Omega; \mathbb{R}^d)$), there exists a unique weak solution $\mathbf{u} \in \mathcal{S}_{\delta, c}(\widehat{\Omega})$ of

$$
\mathcal{B}_\delta^{\mathrm{PD}}(\mathbf{u}, \mathbf{v}) = \langle \mathbf{b}, \mathbf{v} \rangle \qquad \text{for all } \mathbf{v} \in \mathcal{S}_{\delta, c}(\widehat{\Omega}),
$$

satisfying (with dual norm taken relative to $|\cdot|_{\mathcal{S}_\delta}$) the energy stability bound

$$
|\mathbf{u}|_{\mathcal{S}_\delta} \le \|\mathbf{b}\|_{\mathcal{S}_{\delta, c}^*}.
$$

## Depends on

- [Bond-based peridynamic model](bond-based-peridynamic-model.md)
- [Nonlocal energy space and volume-constrained subspace](nonlocal-and-fractional-sobolev-spaces/nonlocal-energy-space-and-volume-constraints.md)

## Proof depends on

- [Bond-based peridynamic model](bond-based-peridynamic-model.md)
- [Nonlocal Poincaré–Friedrichs inequality](nonlocal-and-fractional-sobolev-spaces/nonlocal-poincare-friedrichs-inequality.md)
- [Coercive bounded operators on a real Hilbert space are surjective](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/stampacchia-s-theorem/exists-eq-of-coercive.md)

## Sources

- [T. Mengesha and Q. Du, *Nonlocal Constrained Value Problems for a Linear Peridynamic Navier Equation*, J. Elasticity 116(1) (2014), 27–51](https://doi.org/10.1007/s10659-013-9456-z), Section 3 and Theorems 1, 2, and 4.
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapter 6, Section 6.2.
