# Diffusively coupled oscillator networks and variational splitting

Consider $N \ge 2$ identical smooth $m$-dimensional oscillators coupled through a symmetric graph Laplacian $L$ by $\dot{x}_i = f(x_i) - \sigma \sum_{j=1}^N L_{ij} H(x_j)$. Because $L \mathbf{1} = 0$, the synchronous subspace $x_1 = \cdots = x_N = s(t)$ is invariant, and linearizing in the orthonormal eigenbasis of $L$ decouples the $N - 1$ transverse perturbation modes.

## Definition

Let $N \ge 2$, $m \ge 1$, let $f, H : \mathbb{R}^m \to \mathbb{R}^m$ be $C^1$ vector fields, let $\sigma \in \mathbb{R}$ be a coupling strength, and let $L \in \mathbb{R}^{N \times N}$ be the symmetric positive-semidefinite Laplacian matrix of a finite undirected weighted graph (so $L = L^\top$ and $L\mathbf{1} = 0$). The **diffusively coupled identical oscillator network** is the ODE system on $(\mathbb{R}^m)^N$:

$$
\frac{dx_i}{dt} = f(x_i) - \sigma \sum_{j=1}^N L_{ij} H(x_j) \qquad (1 \le i \le N).
$$

For any global solution $s : \mathbb{R} \to \mathbb{R}^m$ of the isolated oscillator $\dot{s} = f(s)$, the constant-across-nodes profile $x_1(t) = \cdots = x_N(t) = s(t)$ solves the coupled system because $\sum_{j=1}^N L_{ij} H(s(t)) = 0$, defining the **synchronous invariant manifold** $\mathcal{M}_{\mathrm{sync}}$.

Let $0 = \lambda_1 \le \lambda_2 \le \cdots \le \lambda_N$ be the real eigenvalues of $L$ with an orthonormal eigenbasis $q_1, \dots, q_N \in \mathbb{R}^N$ ($q_1 = N^{-1/2}\mathbf{1}$). Expanding small perturbations $\delta x_i(t) = x_i(t) - s(t)$ in this basis as $\xi_k(t) = \sum_{i=1}^N (q_k)_i\, \delta x_i(t) \in \mathbb{R}^m$ yields the **block-diagonalized variational equations**

$$
\frac{d\xi_k}{dt} = \bigl(Df(s(t)) - \sigma \lambda_k DH(s(t))\bigr)\,\xi_k \qquad (k = 1, \dots, N).
$$

The mode $k = 1$ ($\lambda_1 = 0$) represents perturbations tangent to $\mathcal{M}_{\mathrm{sync}}$, while modes $k = 2, \dots, N$ govern transverse linear stability of synchronization.

## Depends on

- [Weighted Laplacian of a multigraph](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Constants are in the kernel of the Laplacian](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian-mul-vec-one.md)
- [The Laplacian of nonnegative weights is positive semidefinite](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)

## Proof depends on

- [Constants are in the kernel of the Laplacian](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian-mul-vec-one.md)
- [The Laplacian of nonnegative weights is positive semidefinite](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)
- [The derivative solves the variational equation](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md)

## Sources

- L. M. Pecora and T. L. Carroll, ["Master stability functions for synchronized coupled systems"](https://doi.org/10.1103/PhysRevLett.80.2109), *Physical Review Letters* 80 (1998), no. 10, 2109–2112, Equations (1)–(4).
- A. Arenas, A. Díaz-Guilera, J. Kurths, Y. Moreno, and C. Zhou, ["Synchronization in complex networks"](https://doi.org/10.1016/j.physrep.2008.09.002), *Physics Reports* 469 (2008), no. 3, 93–153, Section 3.1.
