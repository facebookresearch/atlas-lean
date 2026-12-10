# Frobenius powers of sums of commuting elements

Let $x$ and $y$ be elements of a unital semiring of exponential characteristic $q$. Suppose $xy=yx$; multiplication elsewhere in the semiring need not commute. For every integer $n\geq0$,

$$
(x+y)^{q^n}=x^{q^n}+y^{q^n}.
$$

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), §1.4, pp. 9–10, for commutative rings of prime characteristic and a positive iteration index. The pinned theorem assumes only that this pair commutes in a semiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [add_pow_expChar_pow_of_commute](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Lemmas.lean#L131 "add_pow_expChar_pow_of_commute").
