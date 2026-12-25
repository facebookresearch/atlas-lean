# Jacobian matrix and linearized stability of a nonisothermal stirred-tank steady state

Let $a > 0$, $B > 0$, $A \ge 0$, $b \ge 0$, $h \ge 0$, $c_{\mathrm{in}} \ge 0$, $T_{\mathrm{in}} > 0$, and $T_c > 0$,
and consider the [stirred-tank reactor vector field](cstr-field.md) $f : \mathbb{R} \times (0, \infty) \to \mathbb{R}^2$
with [Arrhenius rate constant](arrhenius-rate-constant.md) $k(T) = A e^{-B/T}$:

$$f(c, T) = \big(a\,(c_{\mathrm{in}} - c) - k(T)\,c,\; a\,(T_{\mathrm{in}} - T) + b\,k(T)\,c - h\,(T - T_c)\big).$$

1. **Regularity and Jacobian matrix.** The vector field $f$ is [continuously differentiable](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
   on $\mathbb{R} \times (0, \infty)$. At any steady state $(c_s, T_s) \in \mathbb{R} \times (0, \infty)$ ($f(c_s, T_s) = (0, 0)$),
   writing $k_s = k(T_s)$, the Jacobian matrix of $f$ at $(c_s, T_s)$ is

    $$J(c_s, T_s) = \begin{pmatrix} -(a + k_s) & -k_s c_s \dfrac{B}{T_s^2} \\ b\,k_s & -(a + h) + b\,k_s c_s \dfrac{B}{T_s^2} \end{pmatrix}.$$

2. **Linearized stability and oscillation period.** Every solution $\epsilon(t)$ of the linearized deviation system
   $\epsilon'(t) = J(c_s, T_s)\,\epsilon(t)$ decays to $0$ as $t \to \infty$ (linear asymptotic stability) if and only if
   every complex eigenvalue of $J(c_s, T_s)$ has strictly negative real part, equivalently

    $$\operatorname{tr} J(c_s, T_s) < 0 \qquad\text{and}\qquad \det J(c_s, T_s) > 0.$$

    If $\det J(c_s, T_s) < 0$, then $J(c_s, T_s)$ has one positive real eigenvalue and one negative real eigenvalue (a saddle).
    If $J(c_s, T_s)$ has a non-real complex-conjugate pair of eigenvalues $\alpha \pm i\omega$ with $\omega > 0$, the
    linearized deviation solutions oscillate with period $2\pi / \omega$.

## Depends on

- [Vector field of the stirred-tank reactor](cstr-field.md)
- [Arrhenius rate constant](arrhenius-rate-constant.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)

## Proof depends on

- [Asymptotic stability of linear ODEs with eigenvalues in the open left half-plane](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/linear-ode-asymptotic-stability.md)
- [Real 2 × 2 matrices: an eigenvalue with Re > 0 iff tr > 0 or det < 0](../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/exists-eigenvalue-re-pos-iff.md)

## Remarks

Since $f$ is $C^1$ on $\mathbb{R} \times (0, \infty)$ and global forward solutions stay in the physical invariant box of
[Global forward existence of the Arrhenius reactor path](exists-arrhenius-path.md),
[Lyapunov's indirect method on `ℝ × ℝ`](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-locally-exponentially-stable-of-has-f.md)
and [Lyapunov's indirect method, instability, for forward solutions](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/not-is-lyapunov-stable-of-has-fderiv-at.md)
transfer Hurwitz stability ($\operatorname{tr} J < 0 < \det J$) to local exponential stability and an eigenvalue with
positive real part ($\operatorname{tr} J > 0$ or $\det J < 0$) to instability of the nonlinear reactor steady state; Rawlings
and Ekerdt (p. 300) state this nonlinear correspondence qualitatively, citing J. Guckenheimer and P. Holmes, *Nonlinear
Oscillations, Dynamical Systems, and Bifurcations of Vector Fields*, Springer, 1983, ch. 1 (not read; unverified).

## Sources

- J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*, 2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/> (printed page numbers): Section 6.3.2, Equations (6.40)–(6.46), pp. 298–300 (linearization, Jacobian matrix $J$, eigenvalue criterion for linear asymptotic stability, and oscillatory period $2\pi / b$).
- J. D. Hedengren, *Exothermic Reactor Simulator for Temperature Control Across an Ignition Boundary*, chapter 2 in *Nonlinear Dynamics, Oscillations, and Stabilization*, volume 7 of *Interactive Control Engineering: Principles and Applications*, Advanced Process Solutions, LLC, 2026, CC BY 4.0, <https://apmonitor.com/apps/books/v07-nonlinear-stabilization/reactor.pdf>: Section 2.4.2, Equation (2.11), p. 30, and Solution 2.4(c), p. S-1 (Jacobian entries and negative determinant giving a saddle).
