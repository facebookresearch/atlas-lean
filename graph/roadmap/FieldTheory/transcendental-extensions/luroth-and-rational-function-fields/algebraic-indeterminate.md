# The indeterminate is algebraic over a nonconstant intermediate field

Let $K$ be a field and $E$ a subfield of the rational function field $K(t)$ with
$K\subsetneq E\subseteq K(t)$. Then $t$ is algebraic over $E$. That is, a nonzero
polynomial in $E[T]$ vanishes when $T$ is replaced by $t$. The allowed choices of
$E$ include $K(t)$ itself.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), proof of Theorem 9.19, p. 119, opening degree comparison and the conclusion about $t$.
- George M. Bergman, [*Lüroth’s Theorem, and some related results, developed as a series of exercises*](https://math.berkeley.edu/~gbergman/grad.hndts/Luroth.pdf), Math 250A, p. 1, observation immediately before exercise (5); the exercise asks for the polynomial relation for a nonconstant element.
- Pinned formal statement: [RatFunc.IntermediateField.isAlgebraic_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/IntermediateField.lean#L179 "RatFunc.IntermediateField.isAlgebraic_X").
