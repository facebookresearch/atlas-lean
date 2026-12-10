# Convergence of the five-point Laplacian

Let $f$ and $g$ be given on $\bar\Omega = [0, 1]^2$ and its boundary, let $u \in C^2(\bar\Omega)$ solve $\Delta u = f$ in $\Omega = (0, 1)^2$ with $u = g$ on $\partial\Omega$, and for $N \ge 2$ let $u_h$ solve the discrete problem $\Delta_h u_h = f$ on $\Omega_h$, $u_h = g$ on $\Gamma_h$ for the [five-point Laplacian](five-point-laplacian.md). Then

1. $\max_{\bar\Omega_h} |u - u_h| \le \tfrac18 \max_{\Omega_h} |\Delta u - \Delta_h u|$;
2. $\max_{\bar\Omega_h} |u - u_h| \to 0$ as $N \to \infty$;
3. if $u \in C^4(\bar\Omega)$, then $\max_{\bar\Omega_h} |u - u_h| \le \dfrac{h^2}{48} M_4$ with $M_4 = \max\bigl(\sup |\partial^4 u/\partial x^4|, \sup |\partial^4 u/\partial y^4|\bigr)$.

The error $u - u_h$ vanishes on $\Gamma_h$ and satisfies $\Delta_h(u - u_h) = \Delta_h u - \Delta u$ on $\Omega_h$, the consistency error, so part 1 is [maximum-norm stability](max-norm-stability-of-the-five-point-laplacian.md), and parts 2 and 3 follow from [consistency](consistency-of-the-five-point-laplacian.md).

## Depends on

- [Five-point Laplacian](five-point-laplacian.md)

## Proof depends on

- [Maximum-norm stability of the five-point Laplacian](max-norm-stability-of-the-five-point-laplacian.md)
- [Consistency of the five-point Laplacian](consistency-of-the-five-point-laplacian.md)

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 2, Theorem 2.5 and Corollary 2.6. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
