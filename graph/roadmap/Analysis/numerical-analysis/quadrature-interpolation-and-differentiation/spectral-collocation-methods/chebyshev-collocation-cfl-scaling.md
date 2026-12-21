# Boundary clustering and explicit CFL time-step scaling of Chebyshev collocation

Because Chebyshev–Gauss–Lobatto nodes cluster quadratically at distance $O(N^{-2})$ near the endpoints $\pm 1$, the boundary-reduced first and second Chebyshev differentiation matrices have spectral radii scaling as $O(N^2)$ and $O(N^4)$, imposing severe explicit CFL restrictions.

Let $N \ge 2$ and let $x_j = \cos(\pi j / N)$ ($0 \le j \le N$) be the Chebyshev–Gauss–Lobatto nodes on $[-1, 1]$, with nilpotent full differentiation matrix $D_N$ ($D_N^{N+1} = 0$). Let $D_N^{(1)}$ denote the $N \times N$ inflow-boundary-reduced advection matrix obtained by removing one boundary row and column from $D_N$, and let $D_N^{(2)}$ denote the $(N - 1) \times (N - 1)$ Dirichlet-reduced second-derivative matrix obtained from rows and columns $1, \dots, N - 1$ of $D_N^2$. Then:

1. (**Quadratic endpoint clustering**) The smallest spacing between adjacent nodes occurs at the endpoints and satisfies

$$
\Delta x_{\min} = x_0 - x_1 = 1 - \cos\!\Bigl(\frac{\pi}{N}\Bigr) = 2 \sin^2\!\Bigl(\frac{\pi}{2N}\Bigr) = \frac{\pi^2}{2 N^2} + O(N^{-4}).
$$

2. (**Diagonal entry and reduced-operator eigenvalue scaling**) The corner entry of $D_N$ satisfies $(D_N)_{0,0} = (2N^2 + 1) / 6 = \Theta(N^2)$, the boundary-reduced advection matrix satisfies $\rho(D_N^{(1)}) = \Theta(N^2)$, and the eigenvalues of the Dirichlet second-derivative matrix $D_N^{(2)}$ are real, negative, and satisfy $\rho(D_N^{(2)}) = \Theta(N^4)$ (with asymptotic leading eigenvalue $\approx -0.048 N^4$).

Consequently, explicit Runge–Kutta time integration of Chebyshev collocation discretizations requires $\Delta t = O(N^{-2})$ for first-order hyperbolic advection and $\Delta t = O(N^{-4})$ for second-order parabolic diffusion, motivating implicit or IMEX time stepping for Chebyshev spectral PDE solvers.

## Depends on

- [Chebyshev spectral differentiation matrix](chebyshev-spectral-differentiation-matrix.md)
- [Entries of the Chebyshev differentiation matrix](entries-of-the-chebyshev-differentiation-matrix.md)

## Proof depends on

- [Chebyshev spectral differentiation matrix](chebyshev-spectral-differentiation-matrix.md)
- [Entries of the Chebyshev differentiation matrix](entries-of-the-chebyshev-differentiation-matrix.md)

## Sources

- [L. N. Trefethen, *Spectral Methods in MATLAB*, SIAM, 2000](https://doi.org/10.1137/1.9780898719598), Chapter 10, pp. 103–110.
- [C. Canuto, M. Y. Hussaini, A. Quarteroni, and T. A. Zang, *Spectral Methods: Fundamentals in Single Domains*, Springer, 2006](https://doi.org/10.1007/978-3-540-30726-6), Sections 4.3.1–4.3.2, pp. 197–206, and Appendix D.2, pp. 519–525.
