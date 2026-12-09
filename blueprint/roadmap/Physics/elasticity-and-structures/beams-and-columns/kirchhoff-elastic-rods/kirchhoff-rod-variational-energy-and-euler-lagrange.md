# Variational derivation of the Kirchhoff rod equations

Critical points of the quadratic bending-and-twisting elastic energy of an inextensible, unshearable rod subject to fixed endpoint positions and frames satisfy the distributed-load-free Kirchhoff equilibrium equations, with the constant internal force $\mathbf{n}$ entering as the Lagrange multiplier for inextensibility.

**Theorem.** Let $L > 0$, let $B_1, B_2, C > 0$, and let $\hat\kappa_1, \hat\kappa_2, \hat\tau \in C^1([0, L]; \mathbb{R})$. Consider smooth inextensible unshearable rod configurations $(\mathbf{r}, R) \in C^3([0, L]; \mathbb{R}^3) \times C^2([0, L]; \mathrm{SO}(3))$ with prescribed endpoint positions $\mathbf{r}(0) = \mathbf{r}_0$, $\mathbf{r}(L) = \mathbf{r}_L$ and frames $R(0) = R_0$, $R(L) = R_L$, and define the **Kirchhoff elastic energy**

$$
\mathcal{E}[\mathbf{r}, R] = \frac{1}{2} \int_0^L \Bigl[ B_1\bigl(\kappa_1 - \hat\kappa_1\bigr)^2 + B_2\bigl(\kappa_2 - \hat\kappa_2\bigr)^2 + C\bigl(\tau - \hat\tau\bigr)^2 \Bigr]\, ds.
$$

If $(\mathbf{r}, R)$ is a regular stationary point of $\mathcal{E}$ over all smooth constraint-preserving variations vanishing at $s = 0, L$, where regularity means the centerline is not a straight segment ($\mathbf{d}_3$ is not constant on $[0, L]$, so the differential of $R \mapsto \int_0^L \mathbf{d}_3\, ds$ is surjective onto $\mathbb{R}^3$), then there exists a constant Lagrange multiplier vector $\mathbf{n} \in \mathbb{R}^3$ such that $(\mathbf{r}, R, \mathbf{n}, \mathbf{m})$ satisfies the distributed-load-free Kirchhoff equilibrium equations

$$
\mathbf{n}' = \mathbf{0}, \qquad \mathbf{m}' + \mathbf{d}_3 \times \mathbf{n} = \mathbf{0},
$$

with $\mathbf{m} = B_1(\kappa_1 - \hat\kappa_1)\mathbf{d}_1 + B_2(\kappa_2 - \hat\kappa_2)\mathbf{d}_2 + C(\tau - \hat\tau)\mathbf{d}_3$. (Straight stationary rods with $\hat\kappa_1 = \hat\kappa_2 = 0$ also satisfy these equations trivially with constant axial force $\mathbf{n} \parallel \mathbf{d}_3$ and constant twisting moment $C(\tau - \hat\tau)$.)

## Depends on

- [Kirchhoff rod static equilibrium equations](kirchhoff-rod-equilibrium-equations.md)
- [Euler–Lagrange equation](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/euler-lagrange-equation.md)

## Proof depends on

- [Kirchhoff rod static equilibrium equations](kirchhoff-rod-equilibrium-equations.md)
- [Euler–Lagrange equation](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/euler-lagrange-equation.md)
- [Cosserat director frame and Darboux strain vector of an inextensible rod](cosserat-rod-director-frame-and-darboux-vector.md)
- [Variational extremum](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/is-variational-extremum.md)

## Sources

- J. Langer and D. A. Singer, "Lagrangian aspects of the Kirchhoff elastic rod", *SIAM Review* 38 (1996), 605–618, Section 2, [doi:10.1137/S0036144593253290](https://doi.org/10.1137/S0036144593253290).
- S. S. Antman, *Nonlinear Problems of Elasticity*, 2nd ed., Applied Mathematical Sciences Vol. 107 (Springer, 2005), Chapter 8, Section 8.6, [doi:10.1007/0-387-27649-1](https://doi.org/10.1007/0-387-27649-1).
