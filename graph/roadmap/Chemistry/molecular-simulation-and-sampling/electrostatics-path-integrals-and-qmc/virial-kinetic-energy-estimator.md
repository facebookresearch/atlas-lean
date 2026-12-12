# Virial versus Thermodynamic Kinetic Energy Estimators in Path Integrals

In the primitive discretized path integral with $P$ beads, the virial and centroid-virial kinetic energy estimators have the same mean as the thermodynamic estimator. The thermodynamic estimator's variance grows linearly in $P$, while both virial variances stay bounded as $P\to\infty$.

Let $d\ge1$, $m>0$, $\hbar>0$ and $\beta>0$, and let $V\in C^2(\mathbb{R}^d)$ satisfy the confinement bound $V(x)\ge c|x|^2-C$ for some $c>0$ and $C\in\mathbb{R}$, together with $|\nabla V(x)|+\|\nabla^2V(x)\|\le C(1+|x|)^k$ for some $k\ge0$. For an integer $P\ge2$ and $\mathbf{x}=(x_1,\dots,x_P)\in(\mathbb{R}^d)^P$ with $x_{P+1}=x_1$, define

$$
U_P(\mathbf{x})=\frac{mP}{2\beta^2\hbar^2}\sum_{k=1}^P|x_k-x_{k+1}|^2,\qquad w_P(\mathbf{x})=\exp\Bigl(-\beta U_P(\mathbf{x})-\frac{\beta}{P}\sum_{k=1}^PV(x_k)\Bigr),
$$

and let $\langle\cdot\rangle_P$ denote expectation with respect to the probability density proportional to $w_P$ on $(\mathbb{R}^d)^P$. With the centroid $\bar x=\frac1P\sum_kx_k$, define the thermodynamic (primitive), virial and centroid-virial kinetic energy estimators

$$
K_{\mathrm{T}}=\frac{dP}{2\beta}-U_P,\qquad K_{\mathrm{V}}=\frac1{2P}\sum_{k=1}^Px_k\cdot\nabla V(x_k),\qquad K_{\mathrm{CV}}=\frac{d}{2\beta}+\frac1{2P}\sum_{k=1}^P(x_k-\bar x)\cdot\nabla V(x_k).
$$

**Theorem.** (a) For every $P\ge2$,

$$
\langle K_{\mathrm{T}}\rangle_P=\langle K_{\mathrm{V}}\rangle_P=\langle K_{\mathrm{CV}}\rangle_P ,
$$

and this common value is the kinetic part of $-\partial_\beta\log\int w_P$, with the bead-number normalization included.

(b) As $P\to\infty$,

$$
\frac{\operatorname{Var}_P(K_{\mathrm{T}})}{P}\to\frac{d}{2\beta^2},
$$

whereas $\sup_{P\ge2}\operatorname{Var}_P(K_{\mathrm{V}})<\infty$ and $\sup_{P\ge2}\operatorname{Var}_P(K_{\mathrm{CV}})<\infty$.

## Context

Kinetic energies, and hence quantum corrections to heat capacities and isotope effects, are routinely computed from path-integral simulations. This theorem explains why the virial estimators are used in practice: the primitive estimator becomes useless as the discretization is refined.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (a), integrate the divergence of the vector fields $\mathbf{x}\,w_P$ and $(\mathbf{x}-\bar{\mathbf{x}})w_P$ over $(\mathbb{R}^d)^P$; their divergences contribute $dP$ and $d(P-1)$ respectively. Use $\mathbf{x}\cdot\nabla U_P=2U_P$ (homogeneity) and $(\mathbf{x}-\bar{\mathbf{x}})\cdot\nabla U_P=2U_P$ (translation invariance), with boundary terms vanishing by the confinement and polynomial growth bounds. For (b), pass to the normal modes of the discrete ring: $\beta U_P$ is a sum of $d(P-1)$ squared Gaussian coordinates under the free measure, giving variance $d(P-1)/(2\beta^2)$, and the potential reweighting is a perturbation that changes this by $o(P)$. The virial estimators are Riemann sums of $x\cdot\nabla V$ along the path, whose moments converge to those of the continuum Brownian-bridge (Feynman-Kac) measure, which gives uniform variance bounds. Prerequisites: Gaussian integration by parts on $(\mathbb{R}^d)^P$, the normal-mode diagonalization of the circulant spring matrix, uniform moment bounds for discretized Brownian bridges under confining potentials, and convergence of the primitive path measure.

## Sources

- M. F. Herman, E. J. Bruskin, B. J. Berne, On path integral Monte Carlo simulations, J. Chem. Phys. 76 (1982) 5150-5155. [doi:10.1063/1.442815](https://doi.org/10.1063/1.442815)
- J. Cao, B. J. Berne, On energy estimators in path integral Monte Carlo simulations: Dependence of accuracy on algorithm, J. Chem. Phys. 91 (1989) 6359-6366. [doi:10.1063/1.457403](https://doi.org/10.1063/1.457403)
