# Removing characteristic factors from a roots-of-unity equation

Let $R$ be a reduced commutative ring with identity and exponential characteristic $q$. For any $x\in R$ and nonnegative integers $k,m$,

$$x^{q^k m}=1\quad\Longleftrightarrow\quad x^m=1.$$

No invertibility assumption on $x$ is needed.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Example 2.10, p. 29, for the case of a field of prime characteristic with $k=m=1$. The equivalence for any $k,m$ in a reduced ring is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ExpChar.pow_prime_pow_mul_eq_one_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Reduced.lean#L45 "ExpChar.pow_prime_pow_mul_eq_one_iff").
