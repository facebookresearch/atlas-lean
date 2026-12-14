# Elementary symmetric polynomials

Let $S$ be a finite set of variables over a commutative semiring $R$ with identity.
For each nonnegative integer $j$, the $j$th **elementary symmetric polynomial** is

$$
e_j=\sum_{\substack{U\subseteq S\\ |U|=j}}\ \prod_{i\in U}X_i.
$$

The indices in a product are distinct. At $j=0$ the only subset is empty and its
product is $1$; for $j>|S|$ the sum is empty and has value $0$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), p. 78, elementary polynomials immediately before Theorem 5.36.
- Keith Conrad, [*Symmetric Polynomials*](https://kconrad.math.uconn.edu/blurbs/galoistheory/symmfunction.pdf), PDF of August 22, 2023, §1, expression for the coefficients in (1.1), p. 1.
- Pinned formal statement: [MvPolynomial.esymm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Symmetric/Defs.lean#L201 "MvPolynomial.esymm").
