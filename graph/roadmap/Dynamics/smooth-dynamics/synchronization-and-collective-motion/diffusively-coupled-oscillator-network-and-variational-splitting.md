# Diffusively coupled oscillator networks and variational splitting

Consider $N \ge 2$ identical smooth $m$-dimensional oscillators coupled through a symmetric graph Laplacian $L$ by $\dot{x}_i = f(x_i) - \sigma \sum_{j=1}^N L_{ij} H(x_j)$. Because $L \mathbf{1} = 0$, the synchronous subspace $x_1 = \cdots = x_N = s(t)$ is invariant, and linearizing in the orthonormal eigenbasis of $L$ decouples the $N - 1$ transverse perturbation modes.

## Definition

Let $N \ge 2$, $m \ge 1$, let $f, H : \mathbb{R}^m \to \mathbb{R}^m$ be smooth ($C^\infty$) maps, let $\sigma \in \mathbb{R}$ be a coupling strength, and let $L \in \mathbb{R}^{N \times N}$ be the Laplacian matrix of a finite undirected graph with nonnegative edge weights (so $L = L^\top$ and $L\mathbf{1} = 0$). The **diffusively coupled identical oscillator network** is the ODE system on $(\mathbb{R}^m)^N$:

$$
\frac{dx_i}{dt} = f(x_i) - \sigma \sum_{j=1}^N L_{ij} H(x_j) \qquad (1 \le i \le N).
$$

A curve $x_1(t) = \cdots = x_N(t) = s(t)$, constant across nodes, solves the coupled system if and only if $s$ solves the isolated oscillator $\dot{s} = f(s)$, because $\sum_{j=1}^N L_{ij} H(s(t)) = 0$; such curves form the **synchronous invariant manifold** $\mathcal{M}_{\mathrm{sync}}$.

Let $0 = \lambda_1 \le \lambda_2 \le \cdots \le \lambda_N$ be the real eigenvalues of $L$ with an orthonormal eigenbasis $q_1, \dots, q_N \in \mathbb{R}^N$ ($q_1 = N^{-1/2}\mathbf{1}$). At the synchronized profile, the derivative of the coupled field is $V_t$, where $(V_t\delta)_i=Df(s(t))\delta_i-\sigma\sum_j L_{ij}DH(s(t))\delta_j$. Put $M_{t,\lambda}=Df(s(t))-\sigma\lambda DH(s(t))$. For every $Lv=\lambda v$ and $y\in\mathbb R^m$, $V_t(v\otimes y)=v\otimes M_{t,\lambda}y$. For each $k$, projection of $V_t\delta$ onto $q_k$ equals $M_{t,\lambda_k}$ applied to the projection of $\delta$. In particular, along a solution $\delta(t)$ of the linearized equation $\dot\delta = V_t\delta$, its modal coordinates $\xi_k(t) = \sum_{i=1}^N (q_k)_i\, \delta_i(t) \in \mathbb{R}^m$ satisfy the **block-diagonalized variational equations**

$$
\frac{d\xi_k}{dt} = \bigl(Df(s(t)) - \sigma \lambda_k DH(s(t))\bigr)\,\xi_k \qquad (k = 1, \dots, N).
$$

Every eigenvalue of $L$ is nonnegative, every $q_k$ with $k \ge 2$ has coordinate sum zero, and the linearized coupled field maps perturbations with coordinate sum zero to perturbations with coordinate sum zero.

## Sources

- L. M. Pecora and T. L. Carroll, ["Master stability functions for synchronized coupled systems"](https://doi.org/10.1103/PhysRevLett.80.2109), *Physical Review Letters* 80 (1998), no. 10, 2109–2112, Equations (1)–(4).
- A. Arenas, A. Díaz-Guilera, J. Kurths, Y. Moreno, and C. Zhou, ["Synchronization in complex networks"](https://doi.org/10.1016/j.physrep.2008.09.002), *Physics Reports* 469 (2008), no. 3, 93–153, Section 3.1.
