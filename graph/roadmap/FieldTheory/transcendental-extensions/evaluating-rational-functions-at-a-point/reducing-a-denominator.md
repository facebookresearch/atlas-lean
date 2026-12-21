# The reduced denominator divides the original denominator

Let $K$ be a field, and let $P,Q\in K[X]$. Regard both polynomials as elements of the rational function field and form $r=P/Q$, using division by zero equal to zero. The normalized monic denominator $D_r$ divides $Q$ in $K[X]$. No hypothesis $Q\ne0$ is needed: if $Q=0$, the denominator of the resulting zero function is $1$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), discussion preceding Lemma 9.24 and the opening of its proof, p. 118, for reduction to lowest terms over a field. The divisibility result including a zero input denominator uses the pinned conventions.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RatFunc.denom_div_dvd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Basic.lean#L955 "RatFunc.denom_div_dvd").
