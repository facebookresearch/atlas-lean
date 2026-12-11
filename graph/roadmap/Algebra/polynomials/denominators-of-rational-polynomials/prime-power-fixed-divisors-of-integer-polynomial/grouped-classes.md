# Grouping the evaluation ideals according to their radical

Let $p$ be a prime and $n\geq1$. For each $j\in\{0,\ldots,p-1\}$ set $M_j=(p,X-j)$ in $\mathbb Z[X]$ and define

$$Q_{n,j}=\bigcap_{\substack{0\leq a<p^n\\a\equiv j\;({\rm mod}\,p)}}(p^n,X-a).$$

Thus $f\in Q_{n,j}$ requires vanishing modulo $p^n$ on all residue classes over $j$, not just at one lift of $j$.

## Depends on

- [Contracting a prime-power condition to a single residue class](one-residue-class.md)
- [Congruence modulo an element of an additive commutative monoid](../../../../GroupTheory/group-basics/congruence-modulo.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideal.md)
- [Radical of an ideal](../../../../RingTheory/commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md)

## Proof depends on

None; this is a definition.

## Expansion

Partition the evaluation ideals by reduction from modulus $p^n$ to modulus $p$. The test concerns only integer-coefficient polynomials, for which evaluation respects congruence.

## Sources

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), arXiv:1304.7450v3 (7 May 2014), §3, Remark 2 and equation (4), p. 10; the equivalent vanishing test is restated on p. 12. Published in *Journal of Algebra* 398 (2014), 227–242.
