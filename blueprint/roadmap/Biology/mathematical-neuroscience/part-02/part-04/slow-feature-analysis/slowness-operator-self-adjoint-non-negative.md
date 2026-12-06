# Slowness operator: self-adjoint, non-negative

This page is about the operator $\mathcal{D}$ to which slow feature analysis on a configuration space leads. It asks how $\mathcal{D}$ behaves with respect to the inner product weighted by the configuration density, on functions that satisfy its natural boundary condition.

Let the configuration space $V \subset \mathbb{R}^d$ be a bounded domain with piecewise smooth boundary $\partial V$ and outward unit normal $n(s)$. An ergodic trajectory $s(t)$ in $V$, with velocity $v = \dot{s}$, has stationary joint density $p_{s,v}(s, v)$ of configuration and velocity; let $p_s(s) > 0$ be the marginal density, $p(v \mid s) = p_{s,v}(s, v)/p_s(s)$ the conditional density of the velocity given the configuration, and

$$K(s) = \int v\, v^{\top}\, p(v \mid s)\, dv$$

the matrix of second moments of the velocity given the configuration. Here $\nabla$ denotes the gradient and $\nabla \cdot$ the divergence.

Define the operator

$$\mathcal{D} g = -\frac{1}{p_s}\, \nabla \cdot \big( p_s\, K \nabla g \big)$$

on sufficiently smooth functions $g : V \to \mathbb{R}$ satisfying the boundary condition $n(s)^{\top} K(s) \nabla g(s) = 0$ on $\partial V$.

**Theorem.** $\mathcal{D}$ is self-adjoint and non-negative with respect to the inner product $(f, g) = \int_V f g\, p_s\, ds$ on functions obeying the boundary condition.

## Expansion

Green's identity gives $(f, \mathcal{D} g) = \int_V \nabla f^{\top} K \nabla g\, p_s\, ds$ when the boundary flux vanishes, which is symmetric in $f, g$ and non-negative when $f = g$ because $K$ is positive semidefinite; this proves the theorem.

## Sources

- M. Franzius, H. Sprekeler, L. Wiskott, "Slowness and sparseness lead to place, head-direction, and spatial-view cells", PLoS Computational Biology 3(8) (2007) e166, Methods "A differential equation for the optimal functions", Theorem 2, <https://doi.org/10.1371/journal.pcbi.0030166>, PMCID PMC1963505.
