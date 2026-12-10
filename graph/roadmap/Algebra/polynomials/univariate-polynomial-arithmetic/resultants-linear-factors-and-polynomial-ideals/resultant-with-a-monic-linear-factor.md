# A monic linear first argument gives polynomial evaluation

Let $R$ be a commutative ring with identity, $r\in R$, and $g\in R[X]$. If $n$ is a nonnegative integer at least the degree of $g$ (using degree $0$ for this bound when $g=0$), then

$$
\operatorname{Res}_{1,n}(X-r,g)=g(r).
$$

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 4, Proposition 4.35(b), p. 58, with $f=X-r$ and a nonzero second polynomial over a field, using its actual degree. The fixed-size formula over any commutative ring is not stated there.
- Pinned Mathlib: [Polynomial.resultant_X_sub_C_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L371 "Polynomial.resultant_X_sub_C_left").
