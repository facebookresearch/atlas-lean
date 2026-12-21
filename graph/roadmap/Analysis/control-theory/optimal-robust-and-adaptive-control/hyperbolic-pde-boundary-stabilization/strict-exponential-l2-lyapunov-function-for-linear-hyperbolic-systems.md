# Strict exponential L² Lyapunov function for linear 1D hyperbolic systems

For a homogeneous linear diagonal 1D hyperbolic system with boundary coupling matrix $K$, the dissipative condition $\rho_1(K) < 1$ implies the existence of an exponentially weighted quadratic $L^2$ Lyapunov functional whose time derivative decays strictly exponentially.

Let $L > 0$, $m + p = n \ge 1$, let $\Lambda_+ \in \mathbb{R}^{m \times m}$ and $\Lambda_- \in \mathbb{R}^{p \times p}$ be constant positive diagonal matrices, and consider the homogeneous linear hyperbolic system $\partial_t \xi_+ + \Lambda_+ \partial_x \xi_+ = 0$, $\partial_t \xi_- - \Lambda_- \partial_x \xi_- = 0$ on $(0, L) \times (0, \infty)$ with boundary feedback $(\xi_+(0, t), \xi_-(L, t))^\top = K (\xi_+(L, t), \xi_-(0, t))^\top$.

Suppose $\rho_1(K) < 1$. Then there exist positive diagonal matrices $P_+ \in \mathcal{D}_{m,+}$, $P_- \in \mathcal{D}_{p,+}$ and constants $\mu > 0$, $\nu > 0$ such that the **Coron–Bastin–d'Andréa-Novel weighted $L^2$ Lyapunov functional**

$$
V(\xi) = \int_0^L \Bigl( \xi_+(x)^\top P_+\, e^{-\mu x}\, \xi_+(x) + \xi_-(x)^\top P_-\, e^{\mu x}\, \xi_-(x) \Bigr)\,dx
$$

is equivalent to $\|\xi\|_{L^2(0, L)}^2$ and satisfies, along every classical (and hence every $L^2$ weak) solution $\xi(\cdot, t)$,

$$
\frac{d}{dt} V\bigl(\xi(\cdot, t)\bigr) \le -\nu\, V\bigl(\xi(\cdot, t)\bigr) \qquad \text{for all } t \ge 0.
$$

Consequently, there exist constants $C \ge 1$ and $\gamma = \nu / 2 > 0$ such that $\|\xi(\cdot, t)\|_{L^2(0, L)} \le C e^{-\gamma t} \|\xi(\cdot, 0)\|_{L^2(0, L)}$ for every initial datum $\xi_0 \in L^2((0, L); \mathbb{R}^n)$.

The proof chooses $D = \operatorname{diag}(D_+, D_-) \in \mathcal{D}_{n,+}$ with $\|D K D^{-1}\|_2 < 1$, sets $P_\pm = D_\pm^2 \Lambda_\pm^{-1}$, integrates $\frac{d}{dt} V$ by parts to obtain a negative interior bulk term $-\mu \int (\xi_+^\top P_+ \Lambda_+ e^{-\mu x} \xi_+ + \xi_-^\top P_- \Lambda_- e^{\mu x} \xi_-)\,dx$ plus a boundary quadratic form that stays negative definite for sufficiently small $\mu > 0$.

## Depends on

- [Linear diagonal hyperbolic system and boundary dissipativity invariants ρ₁ and ρ∞](linear-hyperbolic-system-boundary-coupling-matrix.md)
- [L² energy estimate and uniqueness for symmetric hyperbolic systems](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/energy-estimate-for-symmetric-hyperbolic-systems.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Proof depends on

- [Linear diagonal hyperbolic system and boundary dissipativity invariants ρ₁ and ρ∞](linear-hyperbolic-system-boundary-coupling-matrix.md)
- [L² energy estimate and uniqueness for symmetric hyperbolic systems](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/energy-estimate-for-symmetric-hyperbolic-systems.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Sources

- [J.-M. Coron, B. d'Andréa-Novel, and G. Bastin, A strict Lyapunov function for boundary control of hyperbolic systems of conservation laws, *IEEE Trans. Automat. Control* 52 (2007), 2–11](https://doi.org/10.1109/TAC.2006.887903), Section III, Theorem 1.
- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 2, Theorem 2.3 and Chapter 3, Theorem 3.2.
