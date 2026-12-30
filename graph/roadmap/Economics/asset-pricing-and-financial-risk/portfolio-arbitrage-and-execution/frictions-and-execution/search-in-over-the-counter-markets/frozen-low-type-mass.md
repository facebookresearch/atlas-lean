# Uniform convergence with the low-type mass held fixed

Use $B,C,G$ from the [scalar equation for low-type owners](scalar-equation-for-low-type-owners.md), with $0<s<1$ and $\lambda,\rho,\lambda_u,\lambda_d>0$. Hold the low-type mass fixed at $w\in[0,1]$. The unique nonnegative zero of $G(w,\cdot)$ is

$$
r(w)=\frac{\sqrt{B(w)^2+8\lambda C(w)}-B(w)}{4\lambda}.
$$

It lies in $(0,s)$ and depends continuously on $w$. For any $a\in[0,1]$, independent of $w$, the auxiliary initial value problem

$$
\dot z(t)=G(w,z(t)),\qquad z(0)=a
$$

has a unique real solution on $[0,\infty)$, with right derivative at zero. It stays in $[0,1]$ and satisfies

$$
|z(t)-r(w)|\le |a-r(w)|e^{-\lambda_d t}\le e^{-\lambda_d t}\qquad(t\ge 0).
$$

In particular, convergence to $r(w)$ is uniform in both the frozen mass $w$ and the initial value $a$.

## Depends on

- [Scalar equation for the mass of low-type owners](scalar-equation-for-low-type-owners.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [An integral curve on a set of times](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/integral-curves-of-time-dependent-vector-fields/an-integral-curve-on-a-set-of-times.md)

## Proof depends on

- [Solutions trapped in an interval](../../../../../Dynamics/smooth-dynamics/stability-of-equilibria/exists-forall-has-deriv-at-mem-icc.md)
- [Forward uniqueness](../../../../../Dynamics/smooth-dynamics/stability-of-equilibria/eq-on-ici-of-is-integral-curve-on.md)
- [Two-sided decay estimate for a linear differential inequality](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/abs-le-of-decay.md)
- [Exponential decay to zero](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/tendsto-zero-of-decay.md)

## Sources

- Mathlib, [`IsIntegralCurveOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Basic.lean#L44 "IsIntegralCurveOn"), for the derivative convention on the half-line only. The equilibrium and uniform convergence results for the frozen equation are derived here.
