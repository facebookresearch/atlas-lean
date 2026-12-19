# A uniform bound for the joint critical images of monic quadratics

Let $q$ be an odd prime power and $r\ge2$ an integer. Take distinct monic quadratics $f_i(X)=(X-b_i)^2+c_i$ in $\mathbb F_q[X]$ for $1\le i\le r$. Assume that the family is dynamically irreducible: every composition $f_{i_1}\circ\cdots\circ f_{i_n}$ with $n\ge1$ is irreducible in $\mathbb F_q[X]$, including words with repeated or different indices.

Let $J$ consist of all $c_j$ and their images under all nonempty compositions in the family. With natural logarithms,

$$
|J|\le\left(\frac{1}{(\log 5)^2}+\frac{1}{(\log 2)^2}\right)(\log q)^2\sqrt q.
$$

The bound is uniform in $r$ and implies the earlier bound $|J|\le4(\log q)^2\sqrt q$.

## Depends on

- [The Galois field with pⁿ elements](../../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Substitution of one univariate polynomial into another](../../functional-decomposition-of-polynomials/composition.md)
- [Irreducible elements in a monoid](../../../../divisibility-and-gcd/irreducible-elements.md)
- [Joint image set of the critical values](joint-image-set.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Distinct words in two monic quadratics](distinct-words-in-two-monic-quadratics.md), for distinctness of the tests from two generators.
- [A fixed-length estimate for the joint image set](fixed-length-character-estimate.md), for the count using those tests on the full family.
- For $q\ge5$ the dyadic choice in §3, p. 8, uses an integer $n\ge1$ with $\log q/\log 4\le 2^n<2\log q/\log 4$. The case $q=3$ uses the size of the field instead.

## Related results

- [First repetition among the critical images of a stable quadratic](../stable-quadratic-critical-orbits/first-repetition-bound.md), for a first-repeat index of one quadratic rather than the cardinality of the joint set.

## Sources

- D. R. Heath-Brown and G. Micheli, [*Irreducible polynomials over finite fields produced by composition of quadratics*](https://ora.ox.ac.uk/objects/uuid:133358fd-b8a9-4223-95c7-0870d77cc2bb/files/s02870v881), accepted manuscript, §1, definition, p. 1, (1), p. 2, Theorem 3, p. 3, and §3, pp. 6–8, including the separate case $q=3$ on p. 6 and the choice of word length on p. 8. The [Oxford record](https://ora.ox.ac.uk/objects/uuid:133358fd-b8a9-4223-95c7-0870d77cc2bb) identifies this file as the accepted manuscript and dates acceptance to 31 July 2017 (record read 19 December 2026).
- Journal edition: [*Revista Matemática Iberoamericana* **35** (2019), no. 3, 847–855](https://doi.org/10.4171/rmi/1072) (not read; unverified).
- D. R. Heath-Brown and G. Micheli, [*Irreducible polynomials over finite fields produced by composition of quadratics*](https://arxiv.org/pdf/1701.05031v2), arXiv:1701.05031v2 (27 January 2017), definition, p. 1, (1) and Lemma 1, p. 2, Theorem 3, p. 3, and §3, pp. 6–8, for the earlier formulation with constant $4$ only.
- Mathlib, [`Real.log_two_gt_d9`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/ExponentialBounds.lean#L86-L87 "Real.log_two_gt_d9") and [`Real.log_five_gt_d9`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/ExponentialBounds.lean#L124-L125 "Real.log_five_gt_d9"), for lower bounds on the logarithms in the comparison of constants.
