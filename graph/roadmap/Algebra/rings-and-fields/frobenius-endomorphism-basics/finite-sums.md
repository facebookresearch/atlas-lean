# Taking a Frobenius power term by term in a finite sum

Let $R$ be a commutative semiring with identity and exponential characteristic $q$. Given a finite subset $T$ of any index set $J$, a function $b:J\to R$, and any integer $n\geq0$, one has

$$
\left(\sum_{j\in T} b(j)\right)^{q^n}=\sum_{j\in T} b(j)^{q^n}.
$$

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), §1.4, p. 10, the display for a finite sum in a nonzero commutative ring of prime characteristic and a positive iterate; the pinned statement allows any finite index subset, including the empty subset.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [sum_pow_char_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Lemmas.lean#L354 "sum_pow_char_pow").
