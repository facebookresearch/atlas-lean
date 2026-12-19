# Consistency of the five-point Laplacian

Let $\Delta_h$ be the [five-point Laplacian](five-point-laplacian.md) with mesh size $h = 1/N$, and for a function $v$ on $\bar\Omega = [0, 1]^2$ apply $\Delta_h$ to its restriction to $\bar\Omega_h$.

1. If $v \in C^2(\bar\Omega)$, then $\max_{\Omega_h} |\Delta_h v - \Delta v| \to 0$ as $N \to \infty$.

2. If $v \in C^4(\bar\Omega)$, then

    $$\max_{\Omega_h} |\Delta_h v - \Delta v| \le \frac{h^2}{6} M_4, \qquad M_4 = \max\Bigl(\sup_{\bar\Omega} \Bigl|\frac{\partial^4 v}{\partial x^4}\Bigr|, \sup_{\bar\Omega} \Bigl|\frac{\partial^4 v}{\partial y^4}\Bigr|\Bigr).$$


Each of the two second differences differs from the corresponding second derivative by $\tfrac{h^2}{12}$ times a fourth derivative at an intermediate point.

## Depends on

- [Five-point Laplacian](five-point-laplacian.md)

## Proof depends on

- [Error of the second difference quotient](../../quadrature-interpolation-and-differentiation/numerical-differentiation/second-difference-quotient-error.md)

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 1, the error formula for the three-point difference $D_h^2$ and Theorem 2.1 (consistency of $\Delta_h$). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
