# The sign when the arguments of a resultant are exchanged

For polynomials $f,g$ over a commutative ring with identity and any nonnegative sizes $m,n$,

$$
\operatorname{Res}_{m,n}(f,g)=(-1)^{mn}\operatorname{Res}_{n,m}(g,f).
$$

The sizes travel with their respective polynomials; neither needs to equal the actual degree.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 4, Proposition 4.35(a), p. 58, for nonzero polynomials over a field with their actual degrees. The general fixed-size identity is not stated there.
- Pinned Mathlib: [Polynomial.resultant_comm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L149 "Polynomial.resultant_comm").
