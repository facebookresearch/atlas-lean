# Eigenfunctions meet the slow feature constraints

This page asks whether the eigenfunctions of the slowness operator $\mathcal{D}$ of slow feature analysis on a configuration space meet the constraints of the slow feature problem. These constraints are zero mean, unit variance and pairwise decorrelation under the configuration density.

Let the configuration space $V \subset \mathbb{R}^d$ be a bounded domain with piecewise smooth boundary $\partial V$ and outward unit normal $n(s)$. An ergodic trajectory $s(t)$ in $V$, with velocity $v = \dot{s}$, has stationary joint density $p_{s,v}(s, v)$ of configuration and velocity; let $p_s(s) > 0$ be the marginal density, $p(v \mid s) = p_{s,v}(s, v)/p_s(s)$ the conditional density of the velocity given the configuration, and

$$K(s) = \int v\, v^{\top}\, p(v \mid s)\, dv$$

the matrix of second moments of the velocity given the configuration. Here $\nabla$ denotes the gradient and $\nabla \cdot$ the divergence. For a function $h : V \to \mathbb{R}$ write $\langle h \rangle = \int_V h\, p_s\, ds$, and let $(f, g) = \langle f g \rangle = \int_V f g\, p_s\, ds$.

Define the operator

$$\mathcal{D} g = -\frac{1}{p_s}\, \nabla \cdot \big( p_s\, K \nabla g \big)$$

on sufficiently smooth functions $g : V \to \mathbb{R}$ satisfying the boundary condition $n(s)^{\top} K(s) \nabla g(s) = 0$ on $\partial V$. A function $f \neq 0$ obeying the boundary condition with $\mathcal{D} f = \Delta f$ for a number $\Delta$ is an eigenfunction of $\mathcal{D}$ with eigenvalue $\Delta$. For eigenfunctions $f_1, f_2, \dots$ the constraints are $\langle f_j \rangle = 0$ (zero mean), $\langle f_j^2 \rangle = 1$ (unit variance), and $\langle f_i f_j \rangle = 0$ for $i < j$ (decorrelation).

**Theorem.** Apart from the constant eigenfunction (eigenvalue $0$), suitably normalized eigenfunctions satisfy the zero-mean, unit-variance and decorrelation constraints.

## Expansion

Eigenfunctions of a self-adjoint operator with distinct eigenvalues are orthogonal in $(\cdot,\cdot)$, which here is the covariance, and orthogonality to the constant gives zero mean, proving the theorem.

## Sources

- M. Franzius, H. Sprekeler, L. Wiskott, "Slowness and sparseness lead to place, head-direction, and spatial-view cells", PLoS Computational Biology 3(8) (2007) e166, Methods "A differential equation for the optimal functions", Theorem 3, <https://doi.org/10.1371/journal.pcbi.0030166>, PMCID PMC1963505.
