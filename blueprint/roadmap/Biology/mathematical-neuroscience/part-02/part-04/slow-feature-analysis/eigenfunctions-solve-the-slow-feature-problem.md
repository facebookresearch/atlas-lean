# Eigenfunctions solve the slow feature problem

This page answers which functions solve the slow feature problem on a configuration space when the function space is unrestricted. The answer is given in terms of the eigenfunctions and eigenvalues of the slowness operator $\mathcal{D}$.

Let the configuration space $V \subset \mathbb{R}^d$ be a bounded domain with piecewise smooth boundary $\partial V$ and outward unit normal $n(s)$. An ergodic trajectory $s(t)$ in $V$, with velocity $v = \dot{s}$, has stationary joint density $p_{s,v}(s, v)$ of configuration and velocity; let $p_s(s) > 0$ be the marginal density, $p(v \mid s) = p_{s,v}(s, v)/p_s(s)$ the conditional density of the velocity given the configuration, and

$$K(s) = \int v\, v^{\top}\, p(v \mid s)\, dv$$

the matrix of second moments of the velocity given the configuration. Here $\nabla$ denotes the gradient and $\nabla \cdot$ the divergence. For a function $h : V \to \mathbb{R}$ write $\langle h \rangle = \int_V h\, p_s\, ds$.

The **slow feature problem** asks for $J$ functions $g_1, \dots, g_J$ minimizing the **$\Delta$-values**

$$\Delta(g_j) = \langle \dot{g}_j^2 \rangle_t = \int_V \nabla g_j^{\top} K \nabla g_j \; p_s \, ds$$

subject to $\langle g_j \rangle = 0$, $\langle g_j^2 \rangle = 1$, and $\langle g_i g_j \rangle = 0$ for $i < j$. Here $\dot g_j = \nabla g_j \cdot v$ is the time derivative of $g_j(s(t))$ and $\langle \cdot \rangle_t$ is the time average along the trajectory (the time averages are replaced by configuration averages using ergodicity). In the unrestricted function space the functions $g_j$ are restricted only by sufficient differentiability and integrability.

Define the operator

$$\mathcal{D} g = -\frac{1}{p_s}\, \nabla \cdot \big( p_s\, K \nabla g \big)$$

on sufficiently smooth functions $g : V \to \mathbb{R}$ satisfying the boundary condition $n(s)^{\top} K(s) \nabla g(s) = 0$ on $\partial V$. A function $f \neq 0$ obeying the boundary condition with $\mathcal{D} f = \Delta f$ for a number $\Delta$ is an eigenfunction of $\mathcal{D}$ with eigenvalue $\Delta$.

**Theorem.** The $J$ eigenfunctions with the smallest nonzero eigenvalues solve the slow feature problem in the unrestricted function space.

## Expansion

The Euler–Lagrange equation of the Lagrangian with multipliers for the constraints is $\mathcal{D} g_j = \lambda_j g_j + \text{(multiplier terms)}$, with the natural boundary condition coming from the boundary term of the integration by parts. Expanding any admissible $g$ in the eigenbasis shows that the sum of $\Delta$-values of $J$ orthonormal functions is at least the sum of the $J$ smallest nonzero eigenvalues (Ky Fan / Rayleigh–Ritz), proving the theorem. The operator has the form of the eigenmode operator of an inhomogeneous membrane, so the optimal slow features are oscillatory, varying slowly where the animal moves fast.

## Sources

- M. Franzius, H. Sprekeler, L. Wiskott, "Slowness and sparseness lead to place, head-direction, and spatial-view cells", PLoS Computational Biology 3(8) (2007) e166, Methods "A differential equation for the optimal functions", Theorem 5, <https://doi.org/10.1371/journal.pcbi.0030166>, PMCID PMC1963505.
