# Delta-value equals eigenvalue for eigenfunctions

This page relates two numbers attached to an eigenfunction of the slowness operator $\mathcal{D}$ of slow feature analysis on a configuration space. These are its eigenvalue and its $\Delta$-value, which is the mean square of the time derivative of its output along an ergodic trajectory.

Let the configuration space $V \subset \mathbb{R}^d$ be a bounded domain with piecewise smooth boundary $\partial V$ and outward unit normal $n(s)$. An ergodic trajectory $s(t)$ in $V$, with velocity $v = \dot{s}$, has stationary joint density $p_{s,v}(s, v)$ of configuration and velocity; let $p_s(s) > 0$ be the marginal density, $p(v \mid s) = p_{s,v}(s, v)/p_s(s)$ the conditional density of the velocity given the configuration, and

$$K(s) = \int v\, v^{\top}\, p(v \mid s)\, dv$$

the matrix of second moments of the velocity given the configuration. Here $\nabla$ denotes the gradient and $\nabla \cdot$ the divergence. For a function $h : V \to \mathbb{R}$ write $\langle h \rangle = \int_V h\, p_s\, ds$, and let $(f, g) = \int_V f g\, p_s\, ds$.

The **$\Delta$-value** of a function $g : V \to \mathbb{R}$ is

$$\Delta(g) = \langle \dot{g}^2 \rangle_t = \int_V \nabla g^{\top} K \nabla g \; p_s \, ds,$$

where $\dot g = \nabla g \cdot v$ is the time derivative of $g(s(t))$ and $\langle \cdot \rangle_t$ is the time average along the trajectory (the time average is replaced by the configuration average using ergodicity).

Define the operator

$$\mathcal{D} g = -\frac{1}{p_s}\, \nabla \cdot \big( p_s\, K \nabla g \big)$$

on sufficiently smooth functions $g : V \to \mathbb{R}$ satisfying the boundary condition $n(s)^{\top} K(s) \nabla g(s) = 0$ on $\partial V$. A function $f \neq 0$ obeying the boundary condition with $\mathcal{D} f = \Delta f$ for a number $\Delta$ is an eigenfunction of $\mathcal{D}$ with eigenvalue $\Delta$; it is normalized when $\langle f^2 \rangle = 1$.

**Theorem.** For a normalized eigenfunction $\mathcal{D} f = \Delta f$, the $\Delta$-value of $f$ equals its eigenvalue $\Delta$.

## Expansion

Green's identity gives $(f, \mathcal{D} g) = \int_V \nabla f^{\top} K \nabla g\, p_s\, ds$ when the boundary flux vanishes; taking $f = g$ proves the theorem.

## Sources

- M. Franzius, H. Sprekeler, L. Wiskott, "Slowness and sparseness lead to place, head-direction, and spatial-view cells", PLoS Computational Biology 3(8) (2007) e166, Methods "A differential equation for the optimal functions", Theorem 4, <https://doi.org/10.1371/journal.pcbi.0030166>, PMCID PMC1963505.
