# Viète’s formulas for a product of linear factors

Let $R$ be a commutative ring with identity. Take a finite multiset of elements of $R$,
written $a_1,\ldots,a_n$ with repetitions, and put $P(T)=\prod_{i=1}^n(T-a_i)$.
For each integer $k$ with $0\leq k\leq n$, its coefficient of $T^k$ is

$$
[T^k]P(T)=(-1)^{n-k} e_{n-k}(a_1,\ldots,a_n).
$$

The elementary sum uses the positions in the multiset: equal entries in different
positions are not identified. The empty product is $1$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Chapter 5, coefficient comparison after Remark 5.37(b), p. 79.
- Keith Conrad, [*Symmetric Polynomials*](https://kconrad.math.uconn.edu/blurbs/galoistheory/symmfunction.pdf), PDF of August 22, 2023, §1, equation (1.1), p. 1.
- Pinned formal statement: [Multiset.prod_X_sub_C_coeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Vieta.lean#L98 "Multiset.prod_X_sub_C_coeff").
