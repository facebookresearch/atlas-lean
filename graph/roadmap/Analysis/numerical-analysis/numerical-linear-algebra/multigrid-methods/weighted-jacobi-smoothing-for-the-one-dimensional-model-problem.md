# Weighted Jacobi smoothing for the one-dimensional model problem

Let $N \ge 1$ and let $K$ be the $N \times N$ tridiagonal matrix with $2$ on the diagonal and $-1$ on the two adjacent diagonals, the second-difference matrix of the model problem $-u'' = f$, $u(0) = u(1) = 0$ on $N$ interior points (up to the factor $(N+1)^2$, which does not affect the iteration). For a weight $\omega \in (0, 1]$, the weighted Jacobi iteration $x \mapsto x + \frac{\omega}{2}(b - Kx)$ has iteration matrix $M_\omega = I - \frac{\omega}{2} K$. Then:

1. $M_\omega$ has the eigenvectors $y_j = \bigl(\sin\frac{ij\pi}{N+1}\bigr)_{i=1}^{N}$, $j = 1, \dots, N$, with eigenvalues

    $$\mu_j(\omega) = 1 - \omega + \omega\cos\frac{j\pi}{N+1} = 1 - 2\omega \sin^2\frac{j\pi}{2(N+1)} ;$$

2. **slow damping of smooth modes:** $\mu_1(\omega) = 1 - 2\omega\sin^2\frac{\pi}{2(N+1)} \to 1$ as $N \to \infty$;

3. **damping of oscillatory modes:** for the weight $\omega = 2/3$, $|\mu_j(2/3)| \le \tfrac13$ for every $j$ with $\frac{N+1}{2} \le j \le N$; more precisely, for $\omega \in (0, 1]$

    $$\sup_{\pi/2 \le \phi \le \pi} |1 - \omega + \omega\cos\phi| = \max\bigl(1 - \omega, |1 - 2\omega|\bigr),$$

    and $\omega = 2/3$ is the unique weight minimizing this bound, with value $1/3$.

For $\omega = 1$ (plain Jacobi) the eigenvalues are $\cos\frac{j\pi}{N+1}$, and the highest mode is damped as slowly as the lowest, so plain Jacobi is not a smoother.

## Depends on

## Proof depends on

None.

## Informally uses

- [Eigenvectors of the one-dimensional discrete Dirichlet Laplacian](../../finite-difference-and-finite-volume-methods/numerical-boundary-value-problems/eigenvectors-of-the-one-dimensional-discrete-dirichlet-laplacian.md): use part 1 with $N + 1$ mesh intervals, so $h = 1/(N + 1)$. Multiplying the operator $-D_h^2$ and its eigenvalues by $h^2$ gives $K$ and the eigenvalues $2 - 2\cos(j\pi/(N + 1))$ for the same sine vectors, yielding item 1 above.

## Related topics

- [Jacobi and Gauss–Seidel iteration matrices](../stationary-iterative-methods/jacobi-and-gauss-seidel-iteration-matrices.md)

## Sources

- G. Strang, *Computational Science and Engineering*, draft sections for MIT OpenCourseWare 18.086, spring 2006, Section 6.2: the Jacobi eigenvalues (6) and spectral radius (7), weighted Jacobi (8) with eigenvalues $1 - \omega + \omega\cos j\theta$, and the statement that $\omega = 2/3$ is optimal in damping the high frequencies ($j\theta$ between $\pi/2$ and $\pi$) by at least $1/3$, with Figure 6.8. <https://ocw.mit.edu/courses/18-086-mathematical-methods-for-engineers-ii-spring-2006/resources/am62/>
- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 3, Section 3: the smoothing property of damped Jacobi and its failure for undamped Jacobi. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
