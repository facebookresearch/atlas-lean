# Eyre convex-splitting unconditional energy stability

If a smooth discrete gradient-flow energy decomposes as $E_h(u) = E_c(u) - E_e(u)$ with both $E_c$ and $E_e$ convex, then Eyre's semi-implicit scheme treating $\nabla E_c$ implicitly and $-\nabla E_e$ explicitly decreases $E_h$ monotonically for every time step $\Delta t > 0$.

Let $M \ge 1$, let $V \subseteq \mathbb{R}^M$ be a linear subspace (for instance, $V = \mathbb{R}^M$ for Allen–Cahn, or the zero-mean subspace $V = \{v \in \mathbb{R}^M : \mathbf{1}^\top v = 0\}$ for Cahn–Hilliard), let $u_0 \in \mathbb{R}^M$ determine the affine state space $A = u_0 + V$, and equip $V$ with a discrete inner product $\langle \cdot, \cdot \rangle_h$. Let $\mathcal{G} : V \to V$ be a symmetric positive-definite linear mobility operator (e.g., $\mathcal{G} = I$ for Allen–Cahn, or $\mathcal{G} = -\Delta_h$ on the zero-mean subspace $V$ for Cahn–Hilliard).

Suppose the discrete free energy $E_h \in C^1(\mathbb{R}^M; \mathbb{R})$ splits as

$$
E_h(u) = E_c(u) - E_e(u),
$$

where both $E_c, E_e \in C^1(\mathbb{R}^M; \mathbb{R})$ are convex (so $\langle \nabla_h E_c(v) - \nabla_h E_c(u), v - u \rangle_h \ge 0$ and likewise for $E_e$, where $\nabla_h$ is the discrete gradient with respect to $\langle \cdot, \cdot \rangle_h$). For any time step $\Delta t > 0$, Eyre's first-order convex-splitting step advances $u^n \in A$ to $u^{n+1} \in A$ by solving

$$
\frac{u^{n+1} - u^n}{\Delta t} = -\mathcal{G} \Pi_V\Bigl(\nabla_h E_c(u^{n+1}) - \nabla_h E_e(u^n)\Bigr),
$$

where $\Pi_V$ is the $\langle \cdot, \cdot \rangle_h$-orthogonal projection onto $V$.

**(1) Unconditional energy stability.** For every $\Delta t > 0$ and every step $u^{n+1} \in A$ solving the scheme,

$$
E_h(u^{n+1}) - E_h(u^n) \le -\frac{1}{\Delta t} \Bigl\langle \mathcal{G}^{-1}(u^{n+1} - u^n),\, u^{n+1} - u^n \Bigr\rangle_h \le 0.
$$

**(2) Canonical Ginzburg–Landau convex splitting.** For a spatial discretization of the quartic Ginzburg–Landau energy $E(u)$ with discrete Laplacian $\Delta_h$, setting

$$
E_c(u) = \frac{\varepsilon^2}{2} \langle -\Delta_h u, u \rangle_h + \frac{1}{4} \|u\|_{\ell^4}^4 + \frac{1}{4} |\Omega|_h, \qquad E_e(u) = \frac{1}{2} \|u\|_h^2
$$

gives convex $E_c$ and $E_e$ (with $E_c$ strictly convex and coercive, guaranteeing unique solvability at every step) and satisfies (1) unconditionally for every $\Delta t > 0$.

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](../../../../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/diffusive-energy/phase-field-gradient-flows/ginzburg-landau-free-energy-and-phase-field-flows.md)
- [Theta-method for ordinary differential equations](../../euler-method/is-theta-method-run.md)

## Proof depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](../../../../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/diffusive-energy/phase-field-gradient-flows/ginzburg-landau-free-energy-and-phase-field-flows.md)

## Sources

- [D. J. Eyre, *Unconditionally gradient stable time marching the Cahn–Hilliard equation*, MRS Online Proceedings Library 529 (1998), 39–46](https://doi.org/10.1557/proc-529-39), Section 2, Theorem 1.
- [Q. Du and X. Feng, *The phase field method for geometric moving interfaces and their numerical approximations*, Handbook of Numerical Analysis, Vol. 21, Elsevier, 2020, pp. 425–508](https://doi.org/10.1016/bs.hna.2019.05.001), Section 4.1.
