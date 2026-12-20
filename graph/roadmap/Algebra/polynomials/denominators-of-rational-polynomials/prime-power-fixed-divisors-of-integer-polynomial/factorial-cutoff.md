# A finite generating set from factorial valuations at every exponent

Fix a prime $p$, $n\geq1$ and $0\le j<p$. Let $b$ be the **least** nonnegative integer $k$ with $v_p((pk)!)\geq n$. Then $Q_{n,j}$ is generated in $\mathbb Z[X]$ by the polynomials

$$p^{\,n-v_p((pk)!)}G_k(X-j)\quad(0\le k<b),\qquad G_b(X-j).$$

The last generator is unscaled, including when its valuation weight overshoots the prescribed exponent. This is an ideal generating set; no uniqueness or minimality of the generating set is asserted.

## Depends on

- [Grouping the evaluation ideals according to their radical](grouped-classes.md)
- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [Ordinary powers suffice when the exponent is at most p](small-exponents.md)
- [Extra generators when the exponent exceeds p](larger-exponents.md)
- [Divisibility of the coefficients from successive linear divisions](successive-linear-division.md)
- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)

## Expansion

Use the least cutoff at which no further scalar factor is needed. Higher spaced products are already multiples of the terminal generator; the small- and large-exponent formulas account for all lower degrees. Apply translation to obtain every residue component.

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), arXiv:1304.7450v3 (7 May 2014), §3, Remark 4, p. 15, Remark 5, equation (10), Proposition 3.3 and the formula after it, p. 17. Published in *Journal of Algebra* 398 (2014), 227–242.
