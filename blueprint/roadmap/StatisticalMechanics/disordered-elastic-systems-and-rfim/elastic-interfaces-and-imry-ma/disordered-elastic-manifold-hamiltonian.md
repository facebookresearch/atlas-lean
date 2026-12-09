# Disordered elastic manifold Hamiltonian

A $d$-dimensional disordered elastic manifold models a displacement field $u : \Lambda \to \mathbb{R}^N$ minimizing or thermally sampling the competition between harmonic elastic stiffness and a quenched random pinning potential $V(x, u)$.

Let $d \ge 1$ and $N \ge 1$ be integers, let $\Lambda \subset \mathbb{Z}^d$ be a finite nonempty box with exterior vertex boundary $\partial \Lambda = \{y \in \mathbb{Z}^d \setminus \Lambda : \exists x \in \Lambda,\ \|x - y\|_1 = 1\}$, and fix elastic stiffness $\kappa > 0$, inverse temperature $\beta > 0$, and boundary displacement $\eta : \partial \Lambda \to \mathbb{R}^N$. Let $E(\Lambda)$ denote the set of unordered nearest-neighbor edges $\{x, y\}$ with $x \in \Lambda$ and $y \in \Lambda \cup \partial \Lambda$.

**Definition.** Given a measurable realization of a random pinning potential $V : \Lambda \times \mathbb{R}^N \to \mathbb{R}$ (with $u \mapsto V(x, u)$ locally bounded and growing subquadratically as $\|u\|_2 \to \infty$, ensuring integrability of the Boltzmann weight), the *finite-volume disordered elastic manifold Hamiltonian* with boundary condition $\eta$ is

$$
\mathcal{H}_{\Lambda, V}^{\eta}(u) = \frac{\kappa}{2} \sum_{\{x, y\} \in E(\Lambda)} \|u(x) - u(y)\|_2^2 + \sum_{x \in \Lambda} V\bigl(x, u(x)\bigr),
$$

where $u(y) := \eta(y)$ for $y \in \partial \Lambda$. When an additional quadratic confining well $\frac{m^2}{2}\sum_{x \in \Lambda} \|u(x) - w\|_2^2$ with $m > 0$ and reference position $w \in \mathbb{R}^N$ is included, the Hamiltonian is well-defined also with free or periodic boundary conditions on $\Lambda$.

The associated quenched partition function and finite-volume free energy at inverse temperature $\beta > 0$ are

$$
Z_{\Lambda, \beta, V}^{\eta} = \int_{(\mathbb{R}^N)^\Lambda} \exp\bigl(-\beta\, \mathcal{H}_{\Lambda, V}^{\eta}(u)\bigr)\, \prod_{x \in \Lambda} du(x),
\qquad
F_{\Lambda, \beta, V}^{\eta} = -\frac{1}{\beta} \log Z_{\Lambda, \beta, V}^{\eta},
$$

and the quenched Gibbs measure on $(\mathbb{R}^N)^\Lambda$ has density $(Z_{\Lambda, \beta, V}^{\eta})^{-1} \exp(-\beta\, \mathcal{H}_{\Lambda, V}^{\eta}(u))$ with respect to Lebesgue measure. At zero temperature ($\beta = \infty$), equilibrium configurations are minimizers of $\mathcal{H}_{\Lambda, V}^{\eta}(u)$. The scalar case $N = 1$ represents a domain wall or contact line; $d = 1$ corresponds to an elastic line or directed polymer.

## Depends on

None.

## Proof depends on

None.

## Background

- [Infinite-volume canonical free-energy function and Gibbs law](../../ensembles-and-thermodynamic-limit/ensembles-and-equivalence/canonical-free-energy-and-gibbs-measure.md): canonical Gibbs measure and free-energy framework

## Sources

- T. Giamarchi, "Disordered Elastic Media", in *Encyclopedia of Complexity and Systems Science*, Springer, 2009, pp. 2019–2038, §2, [doi:10.1007/978-0-387-30440-3_127](https://doi.org/10.1007/978-0-387-30440-3_127).
- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, §2.1, [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648).
