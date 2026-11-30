# Order and A-stability of the Gauss–Legendre Runge–Kutta methods

For $s \ge 1$ let $0 < c_1 < \dots < c_s < 1$ be the zeros of the degree-$s$ orthogonal polynomial for the weight $1$ on $[0, 1]$ (the Legendre polynomial transplanted to $[0, 1]$), let $\ell_1, \dots, \ell_s$ be the Lagrange basis polynomials of these nodes, and let the *$s$-stage Gauss method* be the [Runge–Kutta method](runge-kutta-method.md) with

$$a_{ij} = \int_0^{c_i} \ell_j(\tau)\, d\tau, \qquad b_j = \int_0^1 \ell_j(\tau)\, d\tau ,$$

the collocation method at the Gauss–Legendre nodes; its weights are the Gauss–Legendre quadrature weights on $[0, 1]$. For $s = 1$ it is the implicit midpoint rule, and for $s = 2$ it has $c = (\tfrac12 - \tfrac{\sqrt3}{6}, \tfrac12 + \tfrac{\sqrt3}{6})$, $a_{11} = a_{22} = \tfrac14$, $a_{12} = \tfrac14 - \tfrac{\sqrt3}{6}$, $a_{21} = \tfrac14 + \tfrac{\sqrt3}{6}$, $b = (\tfrac12, \tfrac12)$.

This node covers the following theorem. The $s$-stage Gauss method has order exactly $2s$: for every vector field $f$ of class $C^{2s}$ its local error $y_1 - y(t_0 + h)$ is $O(h^{2s+1})$, and no $s$-stage Runge–Kutta method has order greater than $2s$. It is A-stable: its stability function is the $(s, s)$ Padé approximant of $e^z$, which satisfies $|R(z)| \le 1$ for $\operatorname{Re} z \le 0$, with $|R(iy)| = 1$ for real $y$.

## Expansion

A good expansion has separate pages for: the order of a one-step method (local error $O(h^{p+1})$ for smooth $f$); the collocation characterization (the collocation polynomial through the stage values exists and gives exactly the Runge–Kutta method with the coefficients above); the simplifying assumptions $B(p)$, $C(q)$, $D(r)$ and the theorem that $B(p)$, $C(q)$, $D(r)$ with $p \le q + r + 1$ and $p \le 2q + 2$ imply order $p$; the facts that Gauss–Legendre nodes give $B(2s)$ (from the exactness of Gaussian quadrature to degree $2s - 1$), $C(s)$ and $D(s)$; the bound $2s$ for any $s$-stage method; the identification of the stability function with the diagonal Padé approximant; and A-stability from $|R(iy)| = 1$, the location of the poles in the right half-plane and the maximum principle. The Radau IIA methods (order $2s - 1$, L-stable) fit the same scheme.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](runge-kutta-method.md)
- [A-stability and L-stability of a Runge–Kutta method](a-stability-and-l-stability-of-a-runge-kutta-method.md)
- [Lagrange interpolant](../../approximation-theory/lagrange-interpolation/eval-interpolant.md)
- [Orthogonal polynomial for a weight](../numerical-quadrature/orthogonal-polynomial-for-a-weight.md)

## Proof depends on

- [Gaussian quadrature is exact to degree 2n + 1](../numerical-quadrature/gaussian-quadrature-is-exact-to-degree-2n-plus-1.md)
- [Zeros of orthogonal polynomials](../numerical-quadrature/zeros-of-orthogonal-polynomials.md)

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2.2, "Gauss methods" (Gauss quadrature yields $s$-stage implicit methods that are A-stable and have the optimal order $2s$; the $s = 1$ and $s = 2$ cases with the tableau above) and "Radau methods" (order $2s - 1$, L-stability). The collocation formulas for $a_{ij}$ and $b_j$ reproduce that $s = 2$ tableau. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- C. Wulff and M. Oliver, Approximate energy conservation of symplectic A-stable Runge–Kutta methods for Hamiltonian semilinear evolution equations, arXiv:1208.4479v1, 2012, Section 4, conditions (RK1)–(RK4) and the remark that the Gauss–Legendre methods satisfy them, including $|S(z)| \le 1$ on the closed left half-plane. <https://arxiv.org/abs/1208.4479v1>
