# One-dimensional quasilinear hyperbolic balance law on a bounded interval

A one-dimensional quasilinear strictly hyperbolic balance law evolves an $n$-component state $y(x, t)$ on $[0, L]$ along distinct non-zero characteristic speeds coupled at the endpoints $x = 0$ and $x = L$ by boundary feedback conditions.

Let $L > 0$, $T > 0$, $n \ge 1$, and let $\Omega \subseteq \mathbb{R}^n$ be an open neighborhood of an equilibrium state $y^* \in \mathbb{R}^n$ (shifted to $y^* = 0$ without loss of generality). Let $A \in C^2([0, L] \times \Omega; \mathbb{R}^{n \times n})$ and $S \in C^2([0, L] \times \Omega; \mathbb{R}^n)$ with $S(x, 0) = 0$. The **one-dimensional quasilinear hyperbolic balance law** is defined by

$$
\partial_t y + A(x, y)\, \partial_x y = S(x, y) \qquad \text{for } (x, t) \in (0, L) \times (0, T).
$$

The system is **strictly hyperbolic with non-characteristic boundaries** on $[0, L] \times \Omega$ if there exists an integer $m \in \{0, 1, \dots, n\}$ such that for every $(x, y) \in [0, L] \times \Omega$, the matrix $A(x, y)$ has $n$ real distinct non-zero eigenvalues

$$
\lambda_1(x, y) < \dots < \lambda_{n-m}(x, y) < 0 < \lambda_{n-m+1}(x, y) < \dots < \lambda_n(x, y)
$$

with smoothly varying bases of left and right eigenvectors. When $S \equiv 0$ and $A(x, y) = DF(y)$ is a flux Jacobian, the system is a **conservation law**; otherwise $S$ models friction, slope, relaxation, or coupling source terms. Well-posedness on $[0, L]$ prescribes $m$ boundary conditions at $x = 0$ (for the $m$ right-going modes) and $n - m$ boundary conditions at $x = L$ (for the $n - m$ left-going modes), together with $C^1$ or $H^2$ compatibility conditions at $(0, 0)$ and $(L, 0)$.

## Depends on

- [Friedrichs symmetric hyperbolic first-order system](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/symmetric-hyperbolic-first-order-system.md)

## Proof depends on

- [Friedrichs symmetric hyperbolic first-order system](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/symmetric-hyperbolic-first-order-system.md)

## Sources

- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 1, Sections 1.1–1.3 and Chapter 4, Section 4.1.
- [A. Hayat, Boundary stabilization of 1D hyperbolic systems, *Annu. Rev. Control* 52 (2021), 222–242](https://doi.org/10.1016/j.arcontrol.2021.10.009), Section 2.
