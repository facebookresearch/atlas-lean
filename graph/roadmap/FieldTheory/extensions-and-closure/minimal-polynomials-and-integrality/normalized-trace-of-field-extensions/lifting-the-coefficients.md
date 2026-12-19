# Changing the base when the minimal-polynomial coefficients lift

Let $F\subseteq E\subseteq K$ be a tower of fields of characteristic zero, with $K$ algebraic over $F$ and over $E$. Suppose $x\in K$ and its minimal polynomial over $E$ is the image of a polynomial in $F[X]$ under the coefficient map $F[X]\to E[X]$. Then

$$\iota_{E/F}\bigl(\tau_{K/F}(x)\bigr)=\tau_{K/E}(x),$$

where $\iota_{E/F}:F\to E$ is the structure map. The hypothesis concerns the minimal polynomial **over $E$**; it is not a hypothesis that $x$ belongs to $E$.

## Related results

- [Normalized trace from the next coefficient of the minimal polynomial](coefficient-below-the-leading-term.md)
- [Integrality via the coefficients of the minimal polynomial](../is-integral-iff-coeff-mem-range.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.normalizedTrace_algebraMap_of_lifts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/NormalizedTrace.lean#L174 "Algebra.normalizedTrace_algebraMap_of_lifts").
