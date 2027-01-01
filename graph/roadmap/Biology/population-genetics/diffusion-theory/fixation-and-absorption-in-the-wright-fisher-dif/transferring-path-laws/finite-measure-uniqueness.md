# Finite measures agreeing on a generating π-system

Let $(S,\mathcal A)$ be a measurable space, and let $\mathcal C$ be a family of subsets
of $S$ generating $\mathcal A$. Assume that whenever $B,D\in\mathcal C$ and
$B\cap D\ne\varnothing$, the intersection $B\cap D$ belongs to $\mathcal C$.
The family itself may be empty.

Let $\mu$ and $\nu$ be measures on $(S,\mathcal A)$. If $\mu(S)<\infty$,
$\mu(S)=\nu(S)$, and $\mu(B)=\nu(B)$ for every $B\in\mathcal C$, then $\mu=\nu$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`MeasureTheory.ext_of_generate_finite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean#L457-L462)
  and [`IsPiSystem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/PiSystem.lean#L70-L74).
