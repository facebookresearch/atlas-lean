# Discrete maximum principle for the θ-scheme for the heat equation

Let $a < b$ be real numbers and let $J \ge 1$ and $M \ge 0$ be integers. Set $\Delta x = (b - a)/J$ and $x_j = a + j\Delta x$ for $0 \le j \le J$, take a time step $\Delta t > 0$ with $t_m = m\Delta t$, and write $\mu = \Delta t/(\Delta x)^2$ for the mesh ratio of the heat equation $u_t = u_{xx}$ in one space dimension (diffusion coefficient one). Let $\theta \in [0, 1]$ satisfy

$$\mu(1 - \theta) \le \tfrac12 .$$

Suppose that real numbers $U^m_j$, $0 \le j \le J$, $0 \le m \le M$, satisfy the θ-scheme

$$\frac{U^{m+1}_j - U^m_j}{\Delta t} = (1 - \theta)\,\frac{U^m_{j+1} - 2U^m_j + U^m_{j-1}}{(\Delta x)^2} + \theta\,\frac{U^{m+1}_{j+1} - 2U^{m+1}_j + U^{m+1}_{j-1}}{(\Delta x)^2}$$

at every interior point, $1 \le j \le J - 1$ and $0 \le m \le M - 1$; equivalently,

$$(1 + 2\theta\mu)\,U^{m+1}_j = \theta\mu\,\bigl(U^{m+1}_{j+1} + U^{m+1}_{j-1}\bigr) + (1 - \theta)\mu\,\bigl(U^m_{j+1} + U^m_{j-1}\bigr) + \bigl(1 - 2(1 - \theta)\mu\bigr)\,U^m_j .$$

The values $U^0_j$ ($0 \le j \le J$) and $U^m_0$, $U^m_J$ ($0 \le m \le M$) are the initial and boundary values of the Dirichlet initial-boundary-value problem. Let $U_{\min}$ and $U_{\max}$ be the smallest and the largest of these initial and boundary values. Then

$$U_{\min} \le U^m_j \le U_{\max} \qquad (0 \le j \le J,\ 0 \le m \le M).$$

The hypotheses on the scheme are only that the numbers $U^m_j$ satisfy it; nothing is assumed about how they are computed. When $J = 1$ or $M = 0$ there is no interior point, every point is an initial or boundary point, and the bounds hold trivially. Special cases: the explicit scheme ($\theta = 0$) under $\mu \le \frac12$, the Crank–Nicolson scheme ($\theta = \frac12$) under $\mu \le 1$, and the implicit Euler scheme ($\theta = 1$) for every $\mu > 0$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For $0 \le \theta \le \frac12$ the condition $\mu(1 - \theta) \le \frac12$ is more demanding than the $\ell^2$ stability condition $\mu(1 - 2\theta) \le \frac12$; in particular the Crank–Nicolson scheme ($\theta = \frac12$) is $\ell^2$ stable for all $\mu$, whereas the condition $\mu(1 - \theta) \le \frac12$ allows it only for $\mu \le 1$ (Lecture 11, slide 6). Under the same condition $\mu(1 - \theta) \le \frac12$, the error between the solution $u$ of the initial-boundary-value problem and the θ-scheme approximation with exact initial and boundary data satisfies $\max_{j,m} |u(x_j, t_m) - U^m_j| \le T \max_{j,m} |T^m_j|$, where $T = M\Delta t$ and $T^m_j$ is the consistency error at the interior points (Lecture 11, slides 7–10). With the consistency error $O((\Delta x)^2 + \Delta t)$ for $\theta \ne \frac12$ and $O((\Delta x)^2 + (\Delta t)^2)$ for $\theta = \frac12$, the slides conclude that the maximum-norm error is at most a constant times $(\Delta x)^2 + \Delta t$ for the explicit and implicit Euler schemes and at most a constant times $(\Delta x)^2 + (\Delta t)^2$ for the Crank–Nicolson scheme (Lecture 11, slide 11).

## Related topics

- [ℓ² stability of the θ-schemes for the heat equation](l2-stability-of-the-theta-scheme-for-the-heat-equation.md): the $\ell^2$ counterpart, on the unit square.
- [Maximum principle for linear schemes with nonnegative weights](linear-schemes-with-nonnegative-weights-summing-to-one.md): the same bound for explicit schemes on infinite or periodic grids.
- [Unconditional L² stability and second-order convergence of Crank–Nicolson](crank-nicolson-periodic-1d-heat-stability.md)
- [Discrete maximum principle for the five-point Laplacian](../numerical-boundary-value-problems/discrete-maximum-principle-for-the-five-point-laplacian.md): the elliptic counterpart.

## Sources

- E. Süli, *Numerical Solution of Partial Differential Equations*, lecture slides, University of Oxford, 2022, Lecture 11, slides 2–6 and slide 8 (the difference form of the scheme): the discrete maximum principle for the θ-scheme for the Dirichlet initial-boundary-value problem for the heat equation, with $0 \le \theta \le 1$ and $\mu(1 - \theta) \le \frac12$, the rewritten form of the scheme with the coefficients $\theta\mu$, $(1 - \theta)\mu$ and $1 - 2(1 - \theta)\mu$, and the proof that an interior maximum spreads through the stencil to the boundary or the initial line. <https://courses.maths.ox.ac.uk/pluginfile.php/25969/mod_resource/content/3/Lecture11.pdf>
