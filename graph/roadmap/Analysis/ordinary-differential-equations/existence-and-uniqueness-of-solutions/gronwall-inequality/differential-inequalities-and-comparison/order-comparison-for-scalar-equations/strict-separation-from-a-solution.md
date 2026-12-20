# Strict upper and lower solutions separate immediately from an ordered solution

Let $u$ solve $u^{\prime}=f(t,u)$ on $[t_0,T)$, and let $b$ be a strict upper solution there. If $u(t_0)\le b(t_0)$, then $u(t)<b(t)$ for every $t_0<t<T$. For a strict lower solution $a$, the hypothesis $a(t_0)\le u(t_0)$ likewise implies $a(t)<u(t)$ for all later times in the interval. Initial equality is allowed. This comparison uses differentiability of the compared curves and the strict inequalities, not a Lipschitz or monotonicity hypothesis on $f$.

## Depends on

- [Strict upper solution of a scalar ODE](strict-upper-solution.md)
- [Strict lower solution of a scalar ODE](strict-lower-solution.md)
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Comparison with a strict barrier on an interval](../le-of-lt-on-eq.md): at a contact the derivative of the upper curve minus the solution is strictly positive. The strict-barrier estimate supplies weak order on compact time intervals (translate the starting time).
- [Positivity where a zero would have a positive derivative](../../pos-of-nonneg-of-has-deriv-at.md): excludes interior contact once weak order is established.

## Expansion

Attach the right-derivative comparison from the initial endpoint for the gap on each closed subinterval; use the right-sided fencing lemma of pinned Mathlib, MeanValue.lean, line 166, rather than an interior derivative at the starting time.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), author-hosted preliminary version of AMS Graduate Studies in Mathematics 140, §1.5, Lemma 1.2 and (1.67)–(1.68), p. 24. The pinned library has [liminf right-slope fencing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L119 "image_le_of_liminf_slope_right_lt_deriv_boundary") and [right-derivative fencing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L166 "image_le_of_deriv_right_lt_deriv_boundary'"); both conclusions are non-strict.
