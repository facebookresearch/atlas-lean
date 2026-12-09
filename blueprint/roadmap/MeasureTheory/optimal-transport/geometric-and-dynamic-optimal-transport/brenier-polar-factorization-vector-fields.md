# Brenier's polar factorization theorem for vector fields

Any non-degenerate square-integrable vector field $u \in L^2(\Omega; \mathbb{R}^d)$ on a bounded domain $\Omega \subset \mathbb{R}^d$ factors uniquely as $u = (\nabla\psi) \circ s$, where $\psi$ is a convex function and $s : \Omega \to \Omega$ preserves Lebesgue measure, generalizing matrix polar decomposition.

**Theorem (Brenier, 1991).** Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open set of positive Lebesgue measure with normalized Lebesgue measure $\lambda_\Omega := |\Omega|^{-1} \mathcal{L}^d|_{\Omega}$, and let $u \in L^2(\Omega; \mathbb{R}^d)$ be a **non-degenerate** vector field, meaning that $u_\# \lambda_\Omega$ gives zero mass to every Lebesgue-null set in $\mathbb{R}^d$ (in particular, $u_\# \lambda_\Omega \ll \mathcal{L}^d$).

1. **Unique polar factorization:** There exist a convex function $\psi : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ (unique up to an additive constant on the support of $\lambda_\Omega$) and a Lebesgue-measure-preserving map $s : \Omega \to \Omega$ ($s_\# \lambda_\Omega = \lambda_\Omega$, unique $\lambda_\Omega$-a.e.) such that

$$
u(x) = (\nabla \psi)\bigl(s(x)\bigr) \qquad \text{for } \lambda_\Omega\text{-a.e. } x \in \Omega.
$$

2. **Variational characterization:** The measure-preserving factor $s$ is the unique (a.e.) minimizer of $\|u - \sigma\|_{L^2(\lambda_\Omega)}$ (equivalently, the unique maximizer of $\int_\Omega \langle u(x), \sigma(x) \rangle\, d\lambda_\Omega(x)$) over all measure-preserving maps $\sigma : \Omega \to \Omega$, and $\nabla\psi$ is the unique (a.e.) gradient of a convex function satisfying $(\nabla\psi)_\# \lambda_\Omega = u_\# \lambda_\Omega$. Moreover, $s$ equals $(\nabla \psi^*) \circ u$ $\lambda_\Omega$-a.e., where $\psi^*$ is the Fenchel conjugate of $\psi$.

**Proof sketch.** Set $\nu := u_\# \lambda_\Omega \in \mathcal{P}_2(\mathbb{R}^d)$. Since $\lambda_\Omega$ and $\nu$ are both absolutely continuous with respect to $\mathcal{L}^d$, Brenier's theorem yields unique (a.e.) convex potentials $\psi$ and $\psi^*$ such that $(\nabla\psi)_\# \lambda_\Omega = \nu$, $(\nabla\psi^*)_\# \nu = \lambda_\Omega$, and $\nabla\psi \circ \nabla\psi^* = \operatorname{id}$ $\nu$-a.e. Defining $s := (\nabla\psi^*) \circ u$ gives $s_\# \lambda_\Omega = (\nabla\psi^*)_\# (u_\# \lambda_\Omega) = \lambda_\Omega$ and $(\nabla\psi) \circ s = (\nabla\psi \circ \nabla\psi^*) \circ u = u$ $\lambda_\Omega$-a.e. For any measure-preserving $\sigma : \Omega \to \Omega$, Young's inequality $\psi(\sigma(x)) + \psi^*(u(x)) \ge \langle \sigma(x), u(x) \rangle$ integrates to $\int \langle u, \sigma \rangle \le \int \langle u, s \rangle$, with strict inequality unless $\sigma = \nabla\psi^*(u) = s$ a.e.

## Depends on

- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Monge optimal transport problem and transport maps](monge-optimal-transport-problem.md)
- [Fenchel conjugate](../../../Analysis/convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-conj.md)

## Proof depends on

- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Fenchel–Moreau theorem](../../../Analysis/convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-moreau.md)

## Sources

- Y. Brenier, [*Polar factorization and monotone rearrangement of vector-valued functions*](https://doi.org/10.1002/cpa.3160440402), Comm. Pure Appl. Math. 44(4) (1991), 375–417: Theorem 1.1 and Theorem 1.2.
- C. Villani, [*Topics in Optimal Transportation*](https://doi.org/10.1090/gsm/058), Graduate Studies in Mathematics 58, AMS, 2003: Chapter 3, Theorem 3.8.
