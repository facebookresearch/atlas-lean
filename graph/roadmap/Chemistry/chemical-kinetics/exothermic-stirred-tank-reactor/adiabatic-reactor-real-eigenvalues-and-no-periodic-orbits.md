# Adiabatic reactor Jacobian spectrum and absence of periodic orbits

Consider the [dimensionless adiabatic reactor](steady-states-of-the-dimensionless-adiabatic-reactor.md) on
$\mathbb{R} \times (0, \infty)$ with parameters $a \in \mathbb{R}$, $b > 0$, $\beta \ge 0$, and $k(T) = e^{a - b/T}$:

$$c' = 1 - c - k(T)\,c, \qquad T' = 1 - T + \beta\,k(T)\,c, \qquad g_\beta(T) = 1 + \beta\,\frac{k(T)}{1 + k(T)} - T.$$

1. **Real eigenvalues and local stability of steady states.** At any steady state $(c^*, T^*)$ with $T^* > 0$, the
   [Jacobian matrix](jacobian-and-linearized-stability-of-the-nonisothermal-reactor.md) ($a_{\mathrm{dil}} = c_{\mathrm{in}} = T_{\mathrm{in}} = 1$,
   $A = e^a$, $B = b$, $h = 0$) has characteristic polynomial

    $$\chi(\lambda) = (\lambda + 1)\,\big(\lambda - (1 + k(T^*))\,g_\beta'(T^*)\big),$$

    so both eigenvalues are real: $\lambda_1 = -1$ and $\lambda_2 = (1 + k(T^*))\,g_\beta'(T^*)$. Consequently, $(c^*, T^*)$
    is locally exponentially stable whenever $g_\beta'(T^*) < 0$ and not Lyapunov stable whenever $g_\beta'(T^*) > 0$.
    In particular, in the three-steady-state regime $a_+ < a < a_-$ of
    [Exact steady-state count and turning points of the dimensionless adiabatic reactor](exact-steady-state-count-of-the-adiabatic-reactor.md),
    the lower and upper steady states ($T_1$ and $T_3$) are locally exponentially stable and the middle steady state ($T_2$)
    is unstable.

2. **Absence of nonconstant periodic orbits.** If $(c, T) : \mathbb{R} \to \mathbb{R} \times (0, \infty)$ is a $C^1$
   solution of the dimensionless adiabatic reactor equations with period $P > 0$, then $(c, T)$ is constant. In particular,
   no sustained oscillations or Hopf bifurcations occur in the adiabatic reactor.

## Depends on

- [Steady states and an energy invariant of the dimensionless adiabatic reactor](steady-states-of-the-dimensionless-adiabatic-reactor.md)
- [Jacobian matrix and linearized stability of a nonisothermal stirred-tank steady state](jacobian-and-linearized-stability-of-the-nonisothermal-reactor.md)
- [Exact steady-state count and turning points of the dimensionless adiabatic reactor](exact-steady-state-count-of-the-adiabatic-reactor.md)

## Proof depends on

- [Global forward existence of the Arrhenius reactor path](exists-arrhenius-path.md)
- [Lyapunov's indirect method on `ℝ × ℝ`](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-locally-exponentially-stable-of-has-f.md)
- [Lyapunov's indirect method, instability, for forward solutions](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/not-is-lyapunov-stable-of-has-fderiv-at.md)
- [Nondimensionalization of the adiabatic stirred-tank reactor](nondimensionalization-of-the-adiabatic-reactor.md)

## Expansion

Compute the characteristic polynomial of $J$ directly from $c^* = (1 + k(T^*))^{-1}$ and apply Lyapunov's indirect method
for part 1. For part 2, deduce $T + \beta c = 1 + \beta$ on any $P$-periodic orbit from the energy relaxation identity
$(T + \beta c - 1 - \beta)' = -(T + \beta c - 1 - \beta)$, and then integrate $\Phi(T(t)) T'(t) = (T'(t))^2$ over $[0, P]$
for $\beta > 0$ (or linear exponential relaxation for $c$ when $\beta = 0$).

## Sources

- Derived here from [Steady states and an energy invariant of the dimensionless adiabatic reactor](steady-states-of-the-dimensionless-adiabatic-reactor.md) and the two-dimensional Lyapunov indirect-method pages linked above.
- J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*, 2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/>, Section 6.3.1–6.3.2, pp. 288–302, for the adiabatic reactor model and the instability of the middle steady-state branch.
