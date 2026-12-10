# When the resultant over a field vanishes

Let $f,g\in K[X]$ for a field $K$. Compute the resultant at the natural degrees, using $d(0)=0$. Then $\operatorname{Res}(f,g)=0$ if and only if at least one of $f,g$ is nonzero and $f,g$ are not coprime. Here coprimality means that some polynomial combination of $f$ and $g$ equals $1$. The condition excluding two zero inputs matters: with these sizes their resultant is $1$.

## Sources

- [*Resultants*](https://sites.math.rutgers.edu/~tunnell/courses/571/571-f19/resultant.pdf), Rutgers Mathematics 571, PDF of 9 October 2019, p. 1, proposition on a common factor of positive degree and the determinant, for polynomials of specified degrees; the convention for two zero polynomials is not in that statement.
- B. Hassett, [*Introduction to Resultants*](https://www.math.brown.edu/bhassett/teaching/465spring02/465lec11.pdf), Math 465, Lecture 11 (8 February 2002), Problem 11.1 and its justification, pp. 1–2, for the equivalence between a common nonconstant factor and the absence of a Bézout identity for $1$.
- Pinned Mathlib: [Polynomial.resultant_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L912 "Polynomial.resultant_eq_zero_iff").
