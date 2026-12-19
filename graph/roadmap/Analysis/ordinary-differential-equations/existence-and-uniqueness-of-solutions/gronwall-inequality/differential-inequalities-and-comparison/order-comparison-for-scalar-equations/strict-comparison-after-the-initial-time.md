# Strict upper and lower solutions separate immediately from an ordered solution

Let $u$ solve $u^{\prime}=f(t,u)$ on $[t_0,T)$, and let $b$ be a strict upper solution there. If $u(t_0)\le b(t_0)$, then $u(t)<b(t)$ for every $t_0<t<T$. For a strict lower solution $a$, the hypothesis $a(t_0)\le u(t_0)$ likewise implies $a(t)<u(t)$ for all later times in the interval. Initial equality is allowed. This comparison uses differentiability of the compared curves and the strict inequalities, not a Lipschitz or monotonicity hypothesis on $f$.

## Depends on

- [Strict upper and lower solutions of a scalar ODE](strict-lower-and-upper-solutions.md)
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [A function with a derivative at a point is continuous there](../../../../../calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md): apply only at interior times.
- [Comparison by right derivatives at points of contact](../../../../../calculus-in-normed-spaces/frechet-derivatives/comparison-by-right-derivatives-at-contact.md): compare the solution with the upper curve, or the lower curve with the solution, on $[t_0,s]$ for $t_0<s<T$. At equality the two evaluations of $f$ agree. This gives weak order, including at $s$.
- [Fermat's theorem at a local minimum](../../../../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md): test an interior zero of the nonnegative gap $b-u$ or $u-a$ on a segment extending past the proposed contact time.

## Expansion

Record three remaining proof prerequisites for both comparisons. At $t_0$, use `HasDerivWithinAt.continuousWithinAt` for continuity from the right, not the ordinary derivative theorem. Restrict the initial derivative to the right-hand segment by `HasDerivWithinAt.mono` and the ordinary derivatives before $s$ by `HasDerivAt.hasDerivWithinAt`. At a proposed interior contact, use `HasDerivAt.sub` to differentiate $b-u$ or $u-a$, in that order.

Assemble the closed-interval comparisons with interior strictness for both gaps. At a proposed contact time $t\in(t_0,T)$ choose $s$ with $t<s<T$ so that $t$ is interior to the comparison interval. Check that the gap derivative there is positive even when the curves agree initially. Use only the right derivatives at $t_0$.

## Related topics

- [Comparison with a strict barrier on an interval](../le-of-lt-on-eq.md): this version assumes ordinary derivatives even at the initial endpoint.
- [Positivity where a zero would have a positive derivative](../../pos-of-nonneg-of-has-deriv-at.md): this version assumes nonnegativity on the entire nonnegative half-line, not just a time segment.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), author-hosted preliminary version of AMS Graduate Studies in Mathematics 140, §1.5, (1.65)–(1.66) and Lemma 1.2, (1.67)–(1.68) and proof, printed p. 24 (PDF p. 35).
- The pinned library has [liminf right-slope fencing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L119-L126 "image_le_of_liminf_slope_right_lt_deriv_boundary") and [right-derivative fencing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L166-L172 "image_le_of_deriv_right_lt_deriv_boundary'"); both conclusions are non-strict.
- Mathlib, [`HasDerivWithinAt.mono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L370-L372) for restriction to a smaller set.
- Mathlib, [`HasDerivWithinAt.continuousWithinAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L884-L886) for one-sided continuity and [`HasDerivAt.hasDerivWithinAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L382-L383) for restricting an ordinary derivative to the right.
- Mathlib, [`HasDerivAt.sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Add.lean#L356-L358) for differentiating a gap at interior points and [`IsLocalMin.hasDerivAt_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LocalExtr/Basic.lean#L237-L238) for its derivative at a local minimum.
