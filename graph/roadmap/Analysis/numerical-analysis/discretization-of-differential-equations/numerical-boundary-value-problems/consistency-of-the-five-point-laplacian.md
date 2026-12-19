# Consistency of the five-point Laplacian

Let $N$ be a natural number, $h = 1/N$ (read as $0$ when $N = 0$) and $\bar\Omega = [0, 1]^2$. Let $\Delta_h$ be the [five-point Laplacian](five-point-laplacian.md) of mesh width $h$, a function on the interior mesh $\Omega_h = \{(mh, nh) : 1 \le m, n \le N - 1\}$, which is empty when $N \le 1$. For $v : \mathbb{R}^2 \to \mathbb{R}$, apply $\Delta_h$ to the values $v(mh, nh)$ of $v$ at the mesh points, and let

$$\Delta v(x, y) = \frac{\partial^2 v}{\partial x^2}(x, y) + \frac{\partial^2 v}{\partial y^2}(x, y),$$

where $\frac{\partial^2 v}{\partial x^2}(x, y)$ and $\frac{\partial^2 v}{\partial y^2}(x, y)$ are the second derivatives of $t \mapsto v(t, y)$ at $x$ and of $s \mapsto v(x, s)$ at $y$, the second derivatives of $v$ along the horizontal and the vertical line through $(x, y)$. Let $e_N$ be the largest of the errors $|\Delta_h v - \Delta v|$ at the points of $\Omega_h$, with $e_N = 0$ when $\Omega_h$ is empty. Here $v$ is of class $C^k$ on $\bar\Omega$ when it is $k$ times continuously differentiable on the closed square $\bar\Omega$, with derivatives taken within $\bar\Omega$.

1. If $v$ is of class $C^2$ on $\bar\Omega$, then $e_N \to 0$ as $N \to \infty$.

2. If $v$ is of class $C^4$ on $\bar\Omega$, then for every $N$

    $$e_N \le \frac{h^2}{6} M_4, \qquad M_4 = \max\Bigl(\sup_{\bar\Omega} \Bigl|\frac{\partial^4 v}{\partial x^4}\Bigr|, \sup_{\bar\Omega} \Bigl|\frac{\partial^4 v}{\partial y^4}\Bigr|\Bigr),$$

    where $\frac{\partial^4 v}{\partial x^4}(x, y)$ and $\frac{\partial^4 v}{\partial y^4}(x, y)$ are the fourth derivatives of $t \mapsto v(t, y)$ at $x$ and of $s \mapsto v(x, s)$ at $y$, taken within $[0, 1]$.

## Remarks

The source's claims beyond the statement above. For $v \in C^4(\bar\Omega)$, the source writes the error at each interior mesh point as $\Delta_h v(mh, nh) - \Delta v(mh, nh) = \frac{h^2}{12}\bigl(\frac{\partial^4 v}{\partial x^4}(\xi, nh) + \frac{\partial^4 v}{\partial y^4}(mh, \eta)\bigr)$ for some $\xi$ and $\eta$ (Chapter 2, Section 1, p. 8), from the [error of the second difference quotient](../../quadrature-interpolation-and-differentiation/numerical-differentiation/second-difference-quotient-error.md) in each variable.

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Section 1: Theorem 2.1 (consistency of $\Delta_h$), pp. 8–9, which states both parts, and the error formula for the three-point difference $D_h^2$ on p. 8, from which the bound of part 2 follows. The notes give the limit of the three-point difference at a single point (p. 7). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
