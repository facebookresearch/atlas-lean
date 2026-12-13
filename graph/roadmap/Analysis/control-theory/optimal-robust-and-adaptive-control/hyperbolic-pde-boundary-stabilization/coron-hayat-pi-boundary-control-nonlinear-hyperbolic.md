# Coron–Hayat PI boundary stabilization of 1D nonlinear transport equations

Augmenting proportional boundary feedback with an integral boundary state exponentially stabilizes the 1D nonlinear scalar transport equation in $H^2(0, L)$ while rejecting constant boundary disturbances with zero steady-state offset.

Let $L > 0$, let $\lambda \in C^2(\mathbb{R}; (0, \infty))$ be a positive transport speed with $\lambda(u^*) > 0$ at a constant equilibrium $u^* \in \mathbb{R}$, and consider the 1D nonlinear scalar transport equation $\partial_t u + \lambda(u)\, \partial_x u = 0$ on $(0, L) \times (0, \infty)$ subject to an unknown constant boundary disturbance $d \in \mathbb{R}$. Introduce the integral boundary state $z(t)$ governed by $\dot{z}(t) = u(L, t) - u^*$ and apply the **proportional–integral (PI) boundary control law** at $x = 0$:

$$
u(0, t) - u^* = -k_p\bigl(u(L, t) - u^*\bigr) - k_i\, z(t) + d.
$$

**Theorem (Coron–Hayat 2019).** Suppose the proportional gain satisfies $|k_p| < 1$. Then there exists $k_i^* = k_i^*(k_p, L, \lambda(u^*)) > 0$ (Coron–Hayat 2019, Theorems 1 and 2; see also Bastin–Coron 2016, Section 3.4 for the linearized transport–integrator Lyapunov design) such that for every integral gain $k_i \in (0, k_i^*)$, the shifted equilibrium $(u^*, z^*)$ with $z^* = d / k_i$ is locally exponentially stable in $H^2(0, L) \times \mathbb{R}$ for the coupled nonlinear PDE–ODE system. In particular, the boundary output $u(L, t)$ converges exponentially to the setpoint $u^*$ despite the constant disturbance $d$.

## Depends on

- [Coron–Bastin–d'Andréa-Novel H² exponential stabilization of quasilinear hyperbolic systems](dissipative-boundary-condition-h2-stabilization-quasilinear.md)
- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Proof depends on

- [Coron–Bastin–d'Andréa-Novel H² exponential stabilization of quasilinear hyperbolic systems](dissipative-boundary-condition-h2-stabilization-quasilinear.md)
- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Sources

- [J.-M. Coron and A. Hayat, PI controllers for 1-D nonlinear transport equation, *IEEE Trans. Automat. Control* 64 (2019), 4570–4582](https://doi.org/10.1109/TAC.2019.2915003), Sections II–III, Theorems 1 and 2.
- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapter 3, Section 3.4.
