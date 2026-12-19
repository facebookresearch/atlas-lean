# A fixed-length estimate for the joint image set

Let $q\ge5$ be an odd prime power and let $f_i(X)=(X-b_i)^2+c_i$, $1\le i\le r$, be a family of $r\ge2$ distinct monic quadratics in $\mathbb F_q[X]$. Assume every nonempty composition is irreducible over $\mathbb F_q$, allowing repetitions. Let $J$ be the joint image set, including the initial $c_j$.

Fix an integer $n\ge1$ and a finite set $\mathcal F$ of distinct polynomials obtained from words of length $n$ in the family. Write $s=|\mathcal F|$. For the quadratic character $\chi$ of $\mathbb F_q$, with $\chi(0)=0$, $\chi=1$ on nonzero squares and $\chi=-1$ on nonsquares, one has

$$
|J|\le 2^{-s}\sum_{\beta\in\mathbb F_q}\prod_{F\in\mathcal F}(1-\chi(F(\beta))).
$$

The resulting cardinality estimate is

$$
|J|\le 2^{-s}q+2^n s\sqrt q.
$$

The empty product is one. Distinct words giving the same polynomial contribute just one member of $\mathcal F$.

## Depends on

- [The Galois field with pⁿ elements](../../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Substitution of one univariate polynomial into another](../../functional-decomposition-of-polynomials/composition.md)
- [Irreducible elements in a monoid](../../../../divisibility-and-gcd/irreducible-elements.md)
- [Joint image set of the critical values](joint-image-set.md)
- [Quadratic character of a finite field](../../../../../NumberTheory/congruences/power-residues-reciprocity/quadratic-characters-of-finite-fields-and-residu/quadratic-character.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Nonsquare test for a family of irreducible monic quadratics](nonsquare-test-for-monic-families.md), for the positive-length tests used on the full set $J$.
- [Natural degree is multiplicative under polynomial composition](../../functional-decomposition-of-polynomials/degree.md)
- The quadratic character is multiplicative. Each nonempty subset of the distinct monic irreducibles gives a squarefree product. The Weil estimate used here bounds the absolute character sum of that product by $2^n s\sqrt q$ (accepted manuscript, p. 7).

## Expansion

Separate the Weil estimate for a nonempty product of distinct word polynomials from the sum over subsets. Account for the empty subset separately and apply the nonsquare test to a positive-length word after an arbitrary word, including the empty word.

## Sources

- D. R. Heath-Brown and G. Micheli, [*Irreducible polynomials over finite fields produced by composition of quadratics*](https://ora.ox.ac.uk/objects/uuid:133358fd-b8a9-4223-95c7-0870d77cc2bb/files/s02870v881), accepted manuscript, §3, the paragraph defining $J$, the character product, (4), the intervening Weil estimate and (5), p. 7. The [Oxford record](https://ora.ox.ac.uk/objects/uuid:133358fd-b8a9-4223-95c7-0870d77cc2bb) identifies this file as the accepted manuscript and dates acceptance to 31 July 2017 (record read 19 December 2026).
- Mathlib, [`quadraticChar`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean#L120-L124 "quadraticChar"), [`quadraticChar_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean#L130-L131 "quadraticChar_zero"), [`quadraticChar_one_iff_isSquare`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean#L134-L137 "quadraticChar_one_iff_isSquare") and [`quadraticChar_neg_one_iff_not_isSquare`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean#L159-L162 "quadraticChar_neg_one_iff_not_isSquare"), for the character conventions only.
