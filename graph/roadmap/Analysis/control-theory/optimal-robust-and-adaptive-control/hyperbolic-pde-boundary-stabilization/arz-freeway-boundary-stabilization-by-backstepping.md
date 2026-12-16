# Boundary backstepping stabilization of congested ARZ freeway traffic

In the congested regime of the linearized $2 \times 2$ Aw–Rascle–Zhang traffic system on a freeway segment $[0, L]$, outlet boundary feedback designed via a Volterra backstepping transformation drives density–velocity oscillations to zero in finite time and yields $L^2(0, L)$ exponential stability.

Let $L > 0$, $\tau > 0$, $v_f > 0$, $\rho_m > 0$, $\gamma > 0$, and consider the inhomogeneous Aw–Rascle–Zhang traffic system with power-law hesitation pressure $p(\rho) = v_f (\rho / \rho_m)^\gamma$ and matching equilibrium velocity closure $V_{\mathrm{eq}}(\rho) = v_f - p(\rho)$ (so that $V'_{\mathrm{eq}}(\rho) = -p'(\rho)$), linearized around a uniform congested equilibrium $(\rho^*, v^*)$ (with $v^* = V_{\mathrm{eq}}(\rho^*)$, $p^* = p(\rho^*)$, $q^* = \rho^* v^*$) where the two characteristic speeds have opposite signs:

$$
\lambda_1^* = v^* - \gamma p^* < 0 < \lambda_2^* = v^*.
$$

Introducing the linearized Riemann coordinates (Yu–Krstic 2019, eqs. (24)–(25))

$$
w = \tilde{v} + p'(\rho^*)\, \tilde{\rho} = \frac{\gamma p^*}{q^*}\, \tilde{q} - \frac{\gamma p^* - v^*}{v^*}\, \tilde{v}, \qquad \bar{v} = \tilde{v},
$$

with constant upstream inflow flux $\tilde{q}(0, t) = 0$ and actuated downstream outlet control $U(t)$ at $x = L$, the linearized PDE system is

$$
\partial_t w + v^*\, \partial_x w = -\frac{1}{\tau}\, w, \qquad \partial_t \bar{v} - (\gamma p^* - v^*)\, \partial_x \bar{v} = -\frac{1}{\tau}\, w,
$$

with upstream reflection $w(0, t) = -\frac{\gamma p^* - v^*}{v^*}\, \bar{v}(0, t)$. Applying the spatial scaling $\tilde{w}(x, t) = \exp\!\bigl(\frac{x}{\tau v^*}\bigr)\, w(x, t)$ eliminates the diagonal relaxation term in the first equation, producing the heterodirectional cascade

$$
\partial_t \tilde{w} + v^*\, \partial_x \tilde{w} = 0, \qquad \partial_t \bar{v} - (\gamma p^* - v^*)\, \partial_x \bar{v} = -\frac{1}{\tau}\, e^{-x / (\tau v^*)}\, \tilde{w}.
$$

**Theorem (Yu–Krstic 2019).** Using an invertible Volterra integral backstepping transformation $(\tilde{w}, \bar{v}) \mapsto (\tilde{w}, \beta)$ with smooth kernel on the triangle $0 \le \xi \le x \le L$, the resulting full-state outlet feedback law $U(t)$ maps the closed-loop PDE to an exponentially stable decoupled target system whose states converge identically to zero in finite time $T_f = L / v^* + L / (\gamma p^* - v^*)$ (and decay exponentially in an equivalent weighted $L^2(0, L)$ Lyapunov norm).

## Depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)
- [Strict exponential L² Lyapunov function for linear 1D hyperbolic systems](strict-exponential-l2-lyapunov-function-for-linear-hyperbolic-systems.md)

## Proof depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)
- [Strict exponential L² Lyapunov function for linear 1D hyperbolic systems](strict-exponential-l2-lyapunov-function-for-linear-hyperbolic-systems.md)

## Sources

- [H. Yu and M. Krstic, Traffic congestion control for Aw–Rascle–Zhang model, *Automatica* 100 (2019), 38–51](https://doi.org/10.1016/j.automatica.2018.10.040), Sections 2–4, eqs. (24)–(30) and Theorem 1.
