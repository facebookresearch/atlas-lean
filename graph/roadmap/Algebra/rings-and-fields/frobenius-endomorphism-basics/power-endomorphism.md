# The Frobenius power endomorphism

Let $R$ be a commutative semiring with identity and exponential characteristic $q$. Its **Frobenius endomorphism** is the unital semiring homomorphism

$$
F_R:R\longrightarrow R,\qquad x\longmapsto x^q.
$$

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), §1.4, pp. 9–10, for nonzero commutative rings of prime characteristic; the construction here also covers semirings and exponential characteristic one.
- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), Example 7.48, p. 194, for the prime-characteristic ring map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [frobenius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Lemmas.lean#L325 "frobenius").
