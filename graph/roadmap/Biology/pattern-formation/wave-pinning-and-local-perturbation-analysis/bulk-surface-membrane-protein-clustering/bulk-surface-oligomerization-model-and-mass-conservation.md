# Bulk-surface oligomerization model with recruitment feedback and its mass conservation

**Setting.** Let $N \ge 3$. Let $\Omega$ be a [smooth cell](smooth-cell.md) in $\mathbb{R}^{d+1}$ with membrane $\Gamma = \partial\Omega$. That is, $\Omega$ is a bounded, nonempty open set with $0 < |\Omega| < \infty$, its boundary lies in an open tube carrying a smooth signed distance function with unit gradient that is negative exactly in $\Omega$ and zero exactly on $\Gamma$, and $\Gamma$ has finite $d$-dimensional Hausdorff measure. Fix [positive parameters](parameters.md): diffusion coefficients $D_u > 0$ and $D_j > 0$ for $1 \le j \le N$, rates $k_0, k_b, k_d, k_m, k_g > 0$, and release rates $k_j > 0$ for $2 \le j \le N$. The cytosolic ligand $u$ binds the membrane with the [binding flux](binding-flux.md)

$$
f(u, a_1, a_N) = (k_0 + k_b a_N)\, u - k_d a_1,
$$

and the membrane oligomers $a_1, \dots, a_N$ react by the [reaction terms](reaction.md)

$$
\begin{aligned}
R_1 &= f(u, a_1, a_N) - 2 k_m a_1^2 + 2 k_2 a_2 - k_g a_1 \sum_{l=2}^{N-1} a_l + \sum_{l=3}^{N} k_l a_l,\\
R_2 &= k_m a_1^2 - k_g a_1 a_2 - k_2 a_2 + k_3 a_3,\\
R_j &= k_g a_1 a_{j-1} - k_g a_1 a_j - k_j a_j + k_{j+1} a_{j+1}, \qquad 3 \le j \le N - 1,\\
R_N &= k_g a_1 a_{N-1} - k_N a_N.
\end{aligned}
$$

A [classical solution](is-classical-solution.md) $(u, a_1, \dots, a_N)$ satisfies, for $t > 0$,

$$
\partial_t u = D_u \nabla^2 u \ \text{ in } \Omega, \qquad -D_u\, \mathbf{n}\cdot\nabla u = f(u, a_1, a_N) \ \text{ on } \Gamma, \qquad \partial_t a_j = D_j \Delta_\Gamma a_j + R_j(u, a) \ \text{ on } \Gamma \quad (1 \le j \le N),
$$

where $\mathbf{n}$ is the [outward normal](outward-normal.md), the gradient of the signed distance $\rho$, and $\Delta_\Gamma$ the [Laplace–Beltrami operator](surface-laplacian.md), computed on an ambient extension $g$ as $\Delta g - \nabla^2 g(\mathbf{n}, \mathbf{n}) - (\Delta\rho)\, \partial_{\mathbf{n}} g$. The concentrations are real valued, and the membrane fields are restrictions of ambient extensions. Their regularity is as follows:

- for each $t > 0$, $u(t, \cdot)$ is $C^2$ on an open set containing $\overline\Omega$, and each $a_j(t, \cdot)$ is $C^2$ on the tube;
- $u$ is jointly continuous on $[0, \infty) \times \overline\Omega$, and each $a_j$ on $[0, \infty) \times \Gamma$;
- for $t > 0$, $u$ is differentiable in $t$ at every point of $\overline\Omega$, and each $a_j$ at every point of $\Gamma$;
- these time derivatives are jointly continuous on $(0, \infty) \times \overline\Omega$ and on $(0, \infty) \times \Gamma$. A [classical solution of the well-mixed reduced model](is-classical-reduced-solution.md) $(U, a_1, \dots, a_N)$, with $U$ a function of time alone that is continuous on $[0, \infty)$ and differentiable at every $t > 0$, satisfies, for $t > 0$,

$$
|\Omega|\, U'(t) = -\int_\Gamma f\big(U(t), a_1, a_N\big)\, ds, \qquad \partial_t a_j = D_j \Delta_\Gamma a_j + R_j(U(t), a) \ \text{ on } \Gamma \quad (1 \le j \le N),
$$

with the same regularity of the membrane fields; it imposes neither the bulk equation nor the boundary condition, and the statement below makes no claim about a limit $D_u \to \infty$. Write $\mathcal{A}(t) = \sum_{j=1}^{N} j \int_\Gamma a_j(x, t)\, ds$ for the [membrane mass](membrane-mass.md) (each $j$-mer counted $j$ times, $ds$ the surface measure) and $M(t) = \int_\Omega u(x, t)\, dx + \mathcal{A}(t)$ for the [total mass](total-mass.md).

**Theorem (mass conservation and the well-mixed closure).**

1. Every classical solution satisfies $M(t) = M(0)$ for all $t \ge 0$.
2. Every classical solution of the well-mixed reduced model, with $M_0 = U(0)\,|\Omega| + \mathcal{A}(0)$, satisfies:
   - $U(t)\,|\Omega| + \mathcal{A}(t) = M_0$ for all $t \ge 0$;
   - $U(t) = |\Omega|^{-1}\big(M_0 - \mathcal{A}(t)\big)$ for all $t \ge 0$, the [closed cytosol](closed-cytosol.md);
   - for $1 \le j \le N$, $t > 0$ and $x \in \Gamma$, $\partial_t a_j = D_j \Delta_\Gamma a_j + R_j\big(|\Omega|^{-1}(M_0 - \mathcal{A}(t)), a\big)$, a closed nonlocal reaction–diffusion system on the membrane.

## Remarks

The source's claims beyond the statement above. Stolerman et al. state: "All parameters and variables are non-negative real numbers." (p. 5). Their reduction is formal: "Formally, if we assume $D_u \to \infty$ and if the initial concentration of $\hat u$ is constant over $\hat\Omega$, then $\hat u$ no longer depends on space and $u = u(t)$. Therefore, the mass conservation law given by (2.8) implies $\hat u(t)|\hat\Omega| + \sum_{j=1}^{N} j \cdot \int_{\hat\Gamma} \hat a_j\, ds = M_0$ (2.22)" (Section 2.5, p. 8).

## Proof sketch

Differentiating $M$, the bulk term gives $\int_\Omega D_u\nabla^2 u = \int_\Gamma D_u\, \mathbf{n}\cdot\nabla u = -\int_\Gamma f$ by the divergence theorem and the flux boundary condition. On the closed surface $\Gamma$ every Laplace–Beltrami term integrates to zero, and in $\sum_j j\, \partial_t a_j$ the oligomerization terms telescope: each attachment $A_{j-1} + A_1 \to A_j$ removes $j-1$ and $1$ monomer units and adds $j$, and each release reverses this. What remains is exactly $+\int_\Gamma f$ from the $a_1$ equation, which cancels the bulk loss. For the reduced model the same computation applies with $|\Omega|\,U'$ in place of $\int_\Omega \partial_t u$.

## Sources

- Lucas M. Stolerman, Michael Getz, Stefan G. Llewellyn Smith, Michael Holst, Padmini Rangamani, "Stability Analysis of a Bulk–Surface Reaction Model for Membrane Protein Clustering", Bulletin of Mathematical Biology 82 (2020), 30, <https://doi.org/10.1007/s11538-020-00703-4>. Published version of arXiv:1908.05214, cited next; locators there refer to the arXiv version.
- L. M. Stolerman, M. Getz, S. G. Llewellyn Smith, M. Holst, "Stability Analysis of a Bulk-Surface Reaction Model for Membrane-Protein Clustering," arXiv:1908.05214v1, 2019: Section 2.2 (governing equations (2.1)–(2.7), pp. 4–5), Proposition 2.1 (mass conservation, p. 5), Section 2.5, "System Reduction when $D_u \to \infty$" (p. 8). <https://doi.org/10.48550/arXiv.1908.05214>
