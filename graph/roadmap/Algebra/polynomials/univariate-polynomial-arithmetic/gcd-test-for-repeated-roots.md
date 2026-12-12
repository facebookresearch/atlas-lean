# The derivative gcd test for repeated roots

Let $f\in F[X]$ be nonzero, where $F$ is a field, and let $K/F$ be a field extension in which $f$ splits. Write $f'$ for its formal derivative. No root of $f$ in $K$ occurs more than once if and only if the monic greatest common divisor of $f$ and $f'$ in $F[X]$ is $1$. Multiplicities are taken after extending the coefficients to $K$.

## Remarks

The pinned [simple-root criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L460 "Polynomial.nodup_aroots_iff_of_splits") uses [coprimality with the derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L44 "Polynomial.separable_def"). The extension in the theorem only has to split the polynomial; algebraic closedness is not required.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, September 2022, Chapter 2, Proposition 2.21 and proof, pp. 32–33, with Lemma 2.19 for the repeated-root criterion at one root.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, [Lemma 9.12.4, Tag 09H3](https://stacks.math.columbia.edu/tag/09H3), for the irreducible case in an algebraic closure.
