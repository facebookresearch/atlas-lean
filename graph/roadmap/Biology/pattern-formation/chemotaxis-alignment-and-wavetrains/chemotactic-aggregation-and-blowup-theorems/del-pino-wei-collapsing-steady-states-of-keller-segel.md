# del Pino-Wei theorem on collapsing (multi-bubble) steady states of the Keller-Segel system

The stationary Keller–Segel problem on a bounded planar domain has families of steady states that collapse onto any prescribed numbers of interior and boundary points, with masses tending to $8\pi$ per interior and $4\pi$ per boundary point.

Let $\Omega \subset \mathbb{R}^2$ be a bounded domain with smooth boundary and consider steady states of the Keller–Segel system in the form $\Delta v - v + \lambda e^v = 0$ in $\Omega$, $\partial_\nu v = 0$ on $\partial\Omega$, with parameter $\lambda > 0$; the cell density is $u = \lambda e^v$. Let $k, l \ge 0$ be integers with $k + l \ge 1$.

**Theorem (del Pino–Wei 2006).** Under the hypotheses above there is a family of solutions $v_\lambda$ for $\lambda \to 0$ and points $\xi_1, \dots, \xi_k \in \Omega$, $\eta_1, \dots, \eta_l \in \partial\Omega$ such that

$$
\lambda e^{v_\lambda}\,dx \rightharpoonup 8\pi\sum_{i=1}^k \delta_{\xi_i} + 4\pi\sum_{j=1}^l \delta_{\eta_j}, \qquad \lambda\int_\Omega e^{v_\lambda}\,dx \to 8\pi k + 4\pi l .
$$

The concentration points are critical points of a reduced energy built from the Green's function of $-\Delta + 1$ with Neumann data, and are found by a Lyapunov–Schmidt reduction and topological arguments.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [Fredholm alternative for second-order linear elliptic boundary-value problems](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/fredholm-alternative-for-elliptic-bvp.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stationary problem and Liouville-type bubbles as approximate solutions
2. Lyapunov–Schmidt reduction to a finite-dimensional energy on point configurations
3. Existence of critical points of the reduced energy and concentration

## Sources

- [M. del Pino and J. Wei, *Collapsing steady states of the Keller–Segel system*, Nonlinearity 19 (2006), 661-684](https://doi.org/10.1088/0951-7715/19/3/007)
