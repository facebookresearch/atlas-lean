# Extra generators when the exponent exceeds p

For a prime $p$ and $n>p$, let $M_0=(p,X)$ and set $w_{n,k}=p^{\max(0,n-v_p((pk)!))}$. In $\mathbb Z[X]$ the component over zero is

$$Q_{n,0}=M_0^n+(w_{n,p}G_p,\ldots,w_{n,n-1}G_{n-1}),\qquad M_0^n\subsetneq Q_{n,0}.$$

Translation $X\mapsto X-j$ gives the corresponding description for the component over $j$. The extra terms are generators of an ideal, not a requirement that each polynomial be an integer linear combination of just those finitely many terms.

## Depends on

- [Grouping the evaluation ideals according to their radical](grouped-classes.md)
- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)
- [Ordinary ideal powers always give a lower bound](ordinary-power-containments.md)
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [Divisibility of the coefficients from successive linear divisions](successive-linear-division.md)
- [The divisibility of a spaced falling product on multiples of p](spaced-products.md)
- [Ordinary ideal powers always give a lower bound](ordinary-power-containments.md)
- [Contracting a prime-power condition to a single residue class](one-residue-class.md)

## Expansion

Use the successive-division coefficients for containment in the displayed sum. The terms before $p$ are already in the ordinary power. For the strictness compare the exact ordinary ideal order and the value divisibility of a weighted spaced product; translate only after the computation at zero.

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), arXiv:1304.7450v3 (7 May 2014), §3, Proposition 3.2 and its proof, p. 16, and the translation of primary components following Proposition 3.3, p. 17. Published in *Journal of Algebra* 398 (2014), 227–242.
