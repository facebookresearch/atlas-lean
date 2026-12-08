# Synchronous invariance and variational splitting for diffusively coupled oscillators

Let $N \ge 2$ identical smooth $m$-dimensional oscillators, with $m \ge 1$ (the source's
positive-dimensional convention; at $m = 0$ the state space is a singleton), internal dynamics
$f$ and coupling function $H$, be coupled through a symmetric graph Laplacian $L$ with
nonnegative weights by $\dot{x}_i = f(x_i) - \sigma \sum_j L_{ij}\, H(x_j)$. Because
$L \mathbf{1} = 0$ (`EndpointMapMultigraph.laplacian_mulVec_one`), the synchronous subspace
$x_1 = \cdots = x_N = s(t)$ is invariant: synchronized states evolve by the single-oscillator
field $f$, and synchronized curves solve the coupled system if and only if $s$ solves
$\dot{s} = f(s)$. The derivative of the coupled field at a synchronized state is the stated
linearized field. Linearizing about $s(t)$ in the orthonormal eigenbasis of $L$ decouples the
modes: along each eigenpair $L v = \lambda v$, modal perturbations $v \otimes y$ evolve by the
$m$-dimensional variational equation $\dot{y} = Df(s)\,y - \sigma\lambda\, DH(s)\,y$; every
eigenvalue is nonnegative (`EndpointMapMultigraph.posSemidef_laplacian`); sum-zero transverse
perturbations stay transverse; and there is a complete orthonormal eigenbasis whose longitudinal
mode is the normalized constant vector, with all remaining $N - 1$ modes transverse, in which
arbitrary perturbations satisfy the decoupled modal variational equations.

## Sources

- L. M. Pecora and T. L. Carroll, "Master stability functions for synchronized coupled systems", _Physical Review Letters_ 80 (1998), no. 10, 2109–2112, Equations (1)–(4), https://doi.org/10.1103/PhysRevLett.80.2109; A. Arenas, A. Díaz-Guilera, J. Kurths, Y. Moreno, and C. Zhou, "Synchronization in complex networks", _Physics Reports_ 469 (2008), no. 3, 93–153, Section 3.1, https://doi.org/10.1016/j.physrep.2008.09.002.
