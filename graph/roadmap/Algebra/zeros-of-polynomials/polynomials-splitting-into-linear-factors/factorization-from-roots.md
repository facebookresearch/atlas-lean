# Recovering a split polynomial from its multiset of roots

Let $R$ be a commutative integral domain and let $f\in R[X]$ split over $R$. Write $Z_R(f)$ for its finite multiset of roots in $R$, each with its multiplicity. Then

$$f=\operatorname{lc}(f)\prod_{a\in Z_R(f)}(X-a),$$

where the leading coefficient is included as a constant polynomial. For $f=0$ the root multiset is defined to be empty and the leading coefficient is zero. Monicity and distinctness of roots are not assumed.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), p. 31, equation (4) and the multiplicity convention immediately below, for a nonzero polynomial over a field after it splits. The declaration applies in an integral domain and includes zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Splits.eq_prod_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L299 "Polynomial.Splits.eq_prod_roots").
