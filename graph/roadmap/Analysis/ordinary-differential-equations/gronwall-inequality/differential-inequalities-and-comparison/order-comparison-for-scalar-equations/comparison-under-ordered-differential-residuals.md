# Ordered differential residuals preserve order and any strict separation

Suppose $f(t,z)$ is locally Lipschitz in the scalar state uniformly in time, and differentiable real curves $x,y$ on $[t_0,T)$ have graphs in its domain. Assume $x(t_0)\le y(t_0)$ and, throughout this interval,

$$x^{\prime}(t)-f(t,x(t))\le y^{\prime}(t)-f(t,y(t)).$$

Then $x(t)\le y(t)$ throughout $[t_0,T)$. If $x(s)<y(s)$ at any $s$ in that interval, then $x(t)<y(t)$ whenever $s<t<T$. The two residuals may both be nonzero. The claim does not require either curve to solve the equation or $f(t,\cdot)$ to be monotone.

## Depends on

- [Local Lipschitz control in the scalar state, uniform in time](uniform-local-lipschitz-condition-in-the-state.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md): on a compact time segment the two graphs have a common state Lipschitz bound $L$. If $x-y$ were positive, take a component of its positive set with left endpoint $a$ and zero gap there. On it $(x-y)^{\prime}\le L(x-y)$; multiplying by $e^{-L(t-a)}$ gives a nonincreasing function starting at zero, a contradiction.
- [Positivity under a linear lower bound on the derivative](../../pos-of-neg-mul-le-has-deriv-within-at.md): once $d=y-x\ge0$, one has $d^{\prime}\ge-Ld$ on each compact segment. As in the linked positivity principle, $e^{L(t-s)}d(t)$ is nondecreasing there, so positivity at $s$ persists. No infinite-time Lipschitz constant is needed.

## Related topics

- [Nonlinear comparison, forward form](../../norm-le-of-norm-deriv-right-le-comp-norm.md): the nonlinear norm-comparison theorem bounds a norm by a nonnegative scalar solution with an autonomous right-hand side; it does not compare ordered signed residuals.
- [Staying below a threshold on `(0, T)`](../../le-of-deriv-le-mul-sub.md): the scalar threshold result applies to the gap with threshold zero for the weak-order step; persistence of an already strict gap is a separate conclusion.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), author-hosted preliminary version of AMS Graduate Studies in Mathematics 140, §1.5, Theorem 1.3 and (1.70), p. 27. Compare pinned Mathlib’s [non-strict derivative comparison](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L199 "image_le_of_deriv_right_le_deriv_boundary"), [scalar Grönwall estimate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Gronwall.lean#L112 "le_gronwallBound_of_liminf_deriv_right_le") and [approximate trajectory distance bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Gronwall.lean#L162 "dist_le_of_approx_trajectories_ODE_of_mem"). They bound derivatives directly, a linear growth inequality, or the magnitude of errors, respectively.
