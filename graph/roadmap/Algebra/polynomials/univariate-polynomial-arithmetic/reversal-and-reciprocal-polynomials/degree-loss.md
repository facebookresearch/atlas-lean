# The degree lost when reversing a polynomial

Let $f$ be a polynomial over a unital semiring. Write $d(f)$ for its greatest exponent with nonzero coefficient and $v(f)$ for its least such exponent, with both numbers set to $0$ when $f=0$. Reversing through $d(f)$ gives

$$d(\operatorname{rev}(f))=d(f)-v(f).$$

The subtraction is in the natural numbers: for nonzero $f$ the two indices are endpoints of the same nonempty support, and for $f=0$ both sides are zero.

## Sources

- Jayadev Acharya, Hirakendu Das, Olgica Milenkovic, Alon Orlitsky and Shengjun Pan, [*String Reconstruction from Substring Compositions*](https://arxiv.org/pdf/1403.2439v1), arXiv:1403.2439v1 (2014), §6, property R1, p. 7, restricted to one variable: over the integers the degree cannot increase, and for a nonzero polynomial it is unchanged precisely when the variable does not divide the polynomial. The exact drop by the least exponent, with the convention at zero, is the pinned semiring statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.reverse_natDegree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L255 "Polynomial.reverse_natDegree").
