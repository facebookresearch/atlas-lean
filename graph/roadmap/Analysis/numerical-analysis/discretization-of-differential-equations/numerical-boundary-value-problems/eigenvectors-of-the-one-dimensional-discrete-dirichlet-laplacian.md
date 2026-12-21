# Eigenvectors of the one-dimensional discrete Dirichlet Laplacian

Let $N \ge 2$, $h = 1/N$, $I_h = \{h, 2h, \dots, (N - 1)h\}$, and let $C(I_h)$ be the real functions on $I_h$, with the inner product $\langle u, v \rangle_h = h \sum_{k=1}^{N-1} u(kh) v(kh)$ and norm $\|v\|_h$. For $v \in C(I_h)$, extended by $v(0) = v(1) = 0$, let $D_h^2 v(x) = \bigl(v(x + h) - 2v(x) + v(x - h)\bigr)/h^2$ for $x \in I_h$. For $m = 1, \dots, N - 1$ let $\varphi_m(x) = \sin(m\pi x)$, $x \in I_h$. Then:

1. $-D_h^2 \varphi_m = \lambda_m \varphi_m$ with $\lambda_m = \dfrac{4}{h^2} \sin^2 \dfrac{m\pi h}{2}$, and $8 \le \lambda_1 < \lambda_2 < \dots < \lambda_{N-1} < 4/h^2$;
2. $\varphi_1, \dots, \varphi_{N-1}$ form an orthogonal basis of $C(I_h)$, with $\|\varphi_m\|_h^2 = 1/2$;
3. $\|v\|_h \le \|D_h^2 v\|_h / 8$ for every $v \in C(I_h)$.

On the two-dimensional mesh of the five-point Laplacian the products $\varphi_m(x)\varphi_n(y)$ are eigenvectors of $-\Delta_h$ with eigenvalues $\lambda_m + \lambda_n \ge 16$, so $\|\Delta_h^{-1}\| \le 1/16$ in the corresponding discrete $L^2$ norm. Part 1 is the identity $\sin m\pi(x + h) - 2 \sin m\pi x + \sin m\pi(x - h) = 2(\cos m\pi h - 1) \sin m\pi x$; the bound $\lambda_1 \ge 8$ holds because $\lambda_1 = 8$ for $N = 2$ and $\lambda_1$ increases with $N$. Orthogonality follows from the symmetry of $D_h^2$ and the distinctness of the eigenvalues.

## Depends on

- [Five-point Laplacian](five-point-laplacian.md): for the two-dimensional statement after the numbered parts.

## Proof depends on

## Related topics

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $(0, \pi)$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/dirichlet-eigenvalues-eq-nat-sq.md): the continuous eigenvalue problem that these vectors sample.
- [Five-point Laplacian](five-point-laplacian.md)

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 4: the eigenvalues $\lambda_m = \frac{4}{h^2}\sin^2\frac{m\pi h}{2}$ and their bounds, Theorem 2.8 (orthogonal basis and expansion), the stability estimate $\|v\|_h \le \|f\|_h / 8$, and Theorem 2.9 for the two-dimensional operator. The value $\|\varphi_m\|_h^2 = 1/2$ is the elementary sum $\sum_{k=1}^{N-1} \sin^2(m\pi k/N) = N/2$. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
- G. Strang, *Computational Science and Engineering*, draft Section 6.2, "Iterative Methods", MIT OpenCourseWare 18.086, spring 2006: the eigenvalues $2 - 2\cos(j\pi/(N+1))$ of the second-difference matrix. <https://ocw.mit.edu/courses/18-086-mathematical-methods-for-engineers-ii-spring-2006/resources/am62/>
