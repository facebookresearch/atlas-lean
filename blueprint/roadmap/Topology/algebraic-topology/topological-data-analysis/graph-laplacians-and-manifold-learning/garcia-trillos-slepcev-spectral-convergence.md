# García Trillos–Slepčev variational spectral convergence of graph Laplacians

Under the connectivity scaling $\varepsilon_n \gg (\log n)^{p_d} n^{-1/d}$ on a bounded Lipschitz domain $D \subset \mathbb{R}^d$ (and analogously on compact embedded Riemannian submanifolds), the eigenvalues and eigenvectors of unnormalized, random-walk, and symmetric normalized geometric graph Laplacians converge almost surely in $TL^2$ to those of the continuum weighted elliptic operator.

Assume the hypotheses of [Gamma-convergence of random geometric graph Dirichlet energies](graph-dirichlet-energy-gamma-convergence.md) on an open, bounded, connected Lipschitz domain $D \subset \mathbb{R}^d$ ($d \ge 2$) with continuous positive density $\rho$ and $\varepsilon_n \to 0$ satisfying $(\log n)^{p_d} n^{-1/d} / \varepsilon_n \to 0$ (or on a compact $m$-dimensional embedded Riemannian submanifold $M \subset \mathbb{R}^D$ without boundary as in García Trillos–Gerlach–Hein–Slepčev 2020). Let $0 = \lambda_0^{(n)} \le \lambda_1^{(n)} \le \dots \le \lambda_{n-1}^{(n)}$ be the eigenvalues of the rescaled [geometric graph Laplacian](geometric-graph-laplacians.md) $L_{n, \varepsilon_n}$:

- for $L_{n, \varepsilon_n}^{\mathrm{un}}$ (with $L^2(\nu_n)$-orthonormal eigenvectors, whose Dirichlet form satisfies $\langle u, L_{n,\varepsilon_n}^{\mathrm{un}} u\rangle = \frac{1}{2} G_{n, \varepsilon_n}(u)$), the continuum limit operator is $\mathcal{L}_\rho^{\mathrm{un}} u = -\frac{\sigma_\eta}{2\rho} \operatorname{div}(\rho^2 \nabla u)$ with homogeneous Neumann boundary conditions on $\partial D$;
- for $L_{n, \varepsilon_n}^{\mathrm{rw}}$ (with $D$-weighted orthonormal eigenvectors) and $L_{n, \varepsilon_n}^{\mathrm{sym}}$ (whose eigenvectors $v_k^{(n)}$ correspond via $u_k^{(n)} = D^{-1/2} v_k^{(n)}$), the continuum limit operator is $\mathcal{L}_\rho^{\mathrm{rw}} u = -\frac{\sigma_\eta}{2 m_0 \rho^2} \operatorname{div}(\rho^2 \nabla u)$ with homogeneous Neumann boundary conditions (where $m_0 = \int_{\mathbb{R}^d} \eta(\|h\|_2)\,dh$, matching the constant $C_\eta = \sigma_\eta / (2 m_0)$ of [non-uniform density pointwise convergence](non-uniform-density-weighted-laplacian-limit.md)).

Then almost surely, for every fixed index $k \ge 0$:

1. *Eigenvalue convergence:* $\lim_{n \to \infty} \lambda_k^{(n)} = \lambda_k$.
2. *Eigenvector convergence:* every sequence of normalized eigenvectors $u_k^{(n)}$ is precompact in [$TL^2(D)$](tl2-topology-on-point-cloud-functions.md), and every $TL^2$-cluster point $(\nu, u)$ is a normalized eigenfunction of the corresponding continuum operator with eigenvalue $\lambda_k$.

Crucially, this variational route requires only $\varepsilon_n \gg (\log n)^{p_d} n^{-1/d}$, strictly weaker than the pointwise-convergence requirement $\varepsilon_n \gg (\log n / n)^{1/(d+2)}$ of [Belkin–Niyogi](belkin-niyogi-pointwise-convergence.md).

## Depends on

- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](geometric-graph-laplacians.md)
- [The TL² transport topology on measure–function pairs](tl2-topology-on-point-cloud-functions.md)
- [Gamma-convergence of random geometric graph Dirichlet energies](graph-dirichlet-energy-gamma-convergence.md)

## Proof depends on

- [Gamma-convergence of random geometric graph Dirichlet energies](graph-dirichlet-energy-gamma-convergence.md)
- [Laplacian eigenmaps variational embedding theorem](laplacian-eigenmaps-variational-embedding.md)

## Sources

- N. García Trillos and D. Slepčev, [A variational approach to the consistency of spectral clustering](https://doi.org/10.1016/j.acha.2016.09.003), *Applied and Computational Harmonic Analysis* 45 (2018), 239–281, Theorems 1.2 and 1.5 and §5 (pp. 244–249, 266–275).
- N. García Trillos, M. Gerlach, M. Hein, and D. Slepčev, [Error estimates for spectral convergence of the graph Laplacian on random geometric graphs toward the Laplace–Beltrami operator](https://doi.org/10.1007/s10208-019-09436-w), *Foundations of Computational Mathematics* 20 (2020), 827–887, §2.
