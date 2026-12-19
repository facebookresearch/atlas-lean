# Second-order accuracy and stability of the Lax–Wendroff scheme

For $u_t + a u_x = 0$ on $\mathbb{R}$ with constant $a$, mesh size $h$, time step $k$ and Courant number $\nu = ak/h$, the *Lax–Wendroff scheme* is

$$U^{n+1}_j = U^n_j - \tfrac{\nu}{2}\bigl(U^n_{j+1} - U^n_{j-1}\bigr) + \tfrac{\nu^2}{2}\bigl(U^n_{j+1} - 2U^n_j + U^n_{j-1}\bigr).$$

1. **Accuracy.** If $u_0 \in C^4(\mathbb{R})$ has bounded derivatives up to order $4$ and $u(x, t) = u_0(x - at)$, then, with $a \ne 0$ and $\nu$ fixed, so that $k = \nu h/a$, the local error of one step applied to grid values of $u(\cdot, t)$ is

    $$\tfrac{\nu(1 - \nu^2)}{6}\, h^3\, u_0^{(3)}(x_j - at) + O(h^4)$$

    uniformly in $j$ and $t$, so the scheme has order of accuracy two; it is exact when $\nu \in \{-1, 0, 1\}$.

2. **Stability.** Its amplification factor is $g(\theta) = 1 - \nu^2(1 - \cos\theta) - i\nu\sin\theta$, with

    $$|g(\theta)|^2 = 1 - 4\nu^2(1 - \nu^2)\sin^4\tfrac{\theta}{2},$$

    so for fixed $\nu$ the scheme is stable in $\ell^2_h$ if and only if $|\nu| \le 1$.

The second-order term is the diffusion $\tfrac{\nu^2}{2}$ times the second difference needed to cancel the $\tfrac{k^2}{2}u_{tt} = \tfrac{k^2 a^2}{2} u_{xx}$ term of the Taylor expansion in time. For $0 < |\nu| < 1$ some coefficients are negative, so the scheme is not monotone and produces oscillations near discontinuities, as Godunov's theorem requires of a linear second-order scheme.

## Depends on

- [Consistency, stability and convergence of a linear scheme](lax-richtmyer-consistency-stability-and-convergence.md)
- [Von Neumann stability criterion](von-neumann-stability-criterion.md)

## Proof depends on

- [Von Neumann stability criterion](von-neumann-stability-criterion.md)
- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Related topics

- [Godunov's order barrier for linear monotone schemes](godunov-order-barrier-for-linear-monotone-schemes.md)
- [Lax–Wendroff theorem: bounded limits of conservative consistent three-point schemes are weak solutions](../conservative-finite-volume-schemes/lax-wendroff-theorem-limits-of-conservative-schemes.md): a different result, on limits of conservative schemes for nonlinear conservation laws.

## Sources

- B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009, lecture 15: the Lax–Wendroff scheme with diffusion coefficient $\frac{\Delta t}{2}c^2$, its second-order accuracy, the amplification factor $G = (1 - r^2) + r^2\cos(k\Delta x) + ir\sin(k\Delta x)$ (for $u_t = cu_x$), the worst case $G = 1 - 2r^2$ at $k\Delta x = \pi$, and stability for $|r| \le 1$. <https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec15/>
- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 5, Section 2, finite difference methods for the advection equation, with the CFL condition (Section 2.1) and Fourier analysis (Section 2.2). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
