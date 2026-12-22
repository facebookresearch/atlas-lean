# Resultant as a Sylvester determinant

Let $R$ be a commutative ring with identity, and let $f,g\in R[X]$. For any nonnegative integers $m,n$, the resultant with these sizes is the element of $R$ defined by

$$
\operatorname{Res}_{m,n}(f,g)=\det S_{m,n}(f,g),
$$

where $S_{m,n}(f,g)$ is the Sylvester matrix. Without size subscripts, use $m=d(f)$ and $n=d(g)$, where $d(h)$ is the degree of $h$ for $h\ne0$ and $d(0)=0$. Thus two size-zero slots use the empty determinant, equal to $1$.

## Sources

- B. Hassett, [*Introduction to Resultants*](https://www.math.brown.edu/bhassett/teaching/465spring02/465lec11.pdf), Math 465, Lecture 11 (8 February 2002), Definition 11.3, p. 3, for polynomials over a field with sizes equal to their degrees. The arbitrary commutative ring, independent size arguments and zero-polynomial convention are part of the pinned definition.
- Pinned Mathlib: [Polynomial.resultant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L131 "Polynomial.resultant").
