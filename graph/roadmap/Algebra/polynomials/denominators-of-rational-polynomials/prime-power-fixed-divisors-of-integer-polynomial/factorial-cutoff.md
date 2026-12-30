# A finite generating set from factorial valuations at every exponent

Fix a prime $p$ and integers $n\geq 1$ and $0\leq j<p$. Write $Q_{n,j}$ for the ideal of polynomials $f\in\mathbb Z[X]$ such that $p^n\mid f(j+pt)$ for every $t\in\mathbb Z$. Set $G_0=1$ and $G_k(X)=\prod_{h=0}^{k-1}(X-hp)$ for integers $k\geq 1$.

Write $v_p(m)$ for the exponent of $p$ in a positive integer $m$. Let $b$ be the **least** nonnegative integer $k$ with $v_p((pk)!)\geq n$. Then $Q_{n,j}$ is generated in $\mathbb Z[X]$ by the polynomials

$$p^{\,n-v_p((pk)!)}G_k(X-j)\quad(0\le k<b),\qquad G_b(X-j).$$

The last generator is unscaled, including when its valuation weight overshoots the prescribed exponent. This is an ideal generating set; no uniqueness or minimality of the generating set is asserted.

## Depends on

- [Grouping the evaluation ideals according to their radical](grouped-classes.md)
- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Bounds for the factorial valuation cutoff](factorial-cutoff-bounds.md)

## Proof depends on

- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)
- [Remainders modulo spaced products preserve divisibility on a residue class](spaced-product-remainder.md)
- [Divisibility of the coefficients from successive linear divisions](successive-linear-division.md)
- [Contracting a prime-power condition to a single residue class](one-residue-class.md), for the evaluation test.

## Related results

- [Translated weighted generators when the exponent exceeds p](translated-weighted-generators.md)

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), *Journal of Algebra* 398 (2014), 227–242; arXiv:1304.7450v3, §3, Remark 2, (4), p. 10, and Definition 3.1, p. 13, for the notation; Remark 4, p. 15, Remark 5, (10)–(11), Proposition 3.3 and the translation to $Q_{n,j}$ immediately after it, p. 17.
