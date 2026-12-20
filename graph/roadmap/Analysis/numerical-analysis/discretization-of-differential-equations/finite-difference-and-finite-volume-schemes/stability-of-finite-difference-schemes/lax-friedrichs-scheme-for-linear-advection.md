# Accuracy, stability and monotonicity of the Lax–Friedrichs scheme

For the advection equation $u_t + a u_x = 0$ on $\mathbb{R}$ with constant $a$, mesh size $h > 0$, time step $k > 0$ and Courant number $\nu = ak/h$, the *Lax–Friedrichs scheme* is

$$U^{n+1}_j = \tfrac12\bigl(U^n_{j+1} + U^n_{j-1}\bigr) - \tfrac{\nu}{2}\bigl(U^n_{j+1} - U^n_{j-1}\bigr) = \tfrac{1-\nu}{2} U^n_{j+1} + \tfrac{1+\nu}{2} U^n_{j-1}.$$

1. **Accuracy.** If $u_0 \in C^3(\mathbb{R})$ has bounded derivatives up to order $3$ and $u(x, t) = u_0(x - at)$ is the exact solution, then, with $a \ne 0$ and $\nu$ fixed, so that $k = \nu h/a$, the local error of one step applied to grid values of $u(\cdot, t)$ is

    $$u(x_j, t + k) - \Bigl[\tfrac{1-\nu}{2} u(x_{j+1}, t) + \tfrac{1+\nu}{2} u(x_{j-1}, t)\Bigr] = \tfrac{\nu^2 - 1}{2}\, h^2\, u_0''(x_j - at) + O(h^3)$$

    uniformly in $j$ and $t$, so the scheme has order of accuracy one.

2. **Stability.** Its amplification factor is $g(\theta) = \cos\theta - i\nu\sin\theta$, $\theta = \xi h$, with $|g|^2 = \cos^2\theta + \nu^2 \sin^2\theta$; for fixed $\nu$ the scheme is stable in $\ell^2_h$ if and only if $|\nu| \le 1$.

3. **Monotonicity.** For $|\nu| \le 1$ both coefficients are nonnegative and sum to $1$, so each new value is a convex combination of old ones and, for bounded data, $\inf_i U^n_i \le U^{n+1}_j \le \sup_i U^n_i$.

The scheme adds to the unstable centered scheme a numerical diffusion term $\tfrac12(U_{j+1} - 2U_j + U_{j-1})$.

## Depends on

- [Consistency, stability and convergence of a linear scheme](lax-richtmyer-consistency-stability-and-convergence.md)
- [Von Neumann stability criterion](von-neumann-stability-criterion.md)

## Proof depends on

- [Von Neumann stability criterion](von-neumann-stability-criterion.md)
- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Related topics

- [CFL condition: numerical domain of dependence must contain the true one](../cfl-condition-numerical-domain-of-dependence-must-contain-th.md): for this three-point stencil the CFL condition is also $|\nu| \le 1$.
- [Upwind scheme](../upwind-scheme/README.md)

## Sources

- B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009, lecture 15, "Finite Difference Methods for the One-Way Wave Equation": the Lax–Friedrichs scheme as centered differencing with added diffusion, its monotone form with coefficients $(1 \pm r)/2$, its first-order accuracy and the amplification factor $G = \cos(k\Delta x) + ir\sin(k\Delta x)$ (for $u_t = cu_x$), stable for $|r| \le 1$. <https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec15/>
- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 3.2 (the Lax–Friedrichs formula among the model schemes) and Section 4.4 (applications of Theorem 4.8). <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
