# Relative primality at incomparable divisor indices

Let $b_1,b_2,\ldots$ be nonzero elements of a commutative gcd-domain $R$ and set $a_n=\prod_{d\mid n}b_d$ for each positive integer $n$, using its positive divisors. Then $(a_n)$ has strong divisibility if and only if the following holds:

For every pair $m,n\ge1$ with **neither** $m\mid n$ **nor** $n\mid m$, every common divisor of $b_m$ and $b_n$ is a unit of $R$.

No coprimality condition is imposed on factors at comparable indices. Relative primality here means having a unit gcd; no Bézout identity is assumed.

## Depends on

- [Strong divisibility in a gcd-domain](gcd-of-sequence-terms.md)
- [Positive divisors of a natural number](positive-divisors-of-a-natural-number.md): $D(n)$ indexes the factors of $a_n$.
- [Relative primality in a monoid](../relative-primality-in-a-monoid/statement.md): the condition on two factors concerns their common divisors, not a linear combination.
- [Divisibility antichains](../../../NumberTheory/additive-number-theory/complete-sequences/complete-sequences-of-smooth-numbers/antichain.md): for distinct $m,n$, incomparability means that $\{m,n\}$ is an antichain.

## Proof depends on

- [Product over a finite set difference](product-over-a-set-difference.md): for $g=\gcd(m,n)$ the common index set $D(m)\cap D(n)$ is $D(g)$, giving the common factor $a_g$.
- [Gcd monoid structure](gcd-monoid.md): the multiplicative structure of the domain with a choice of gcd representatives, without any normalization.
- [Extracting a common factor from a gcd](extracting-a-common-factor-from-a-gcd.md): the gcd of $a_m$ and $a_n$ is associated to $a_g$ times the gcd of the two remaining products.
- [Unit gcd and relative primality](unit-gcd-and-relative-primality.md): after cancelling the nonzero factor $a_g$, the remaining gcd must be a unit.
- [A gcd with a product divides the product of the gcds](gcd-with-a-product.md): this gives the finite-product rule for relative primality across the two remaining index sets.

## Related results

- [Common divisors of a finite family](https://github.com/facebookresearch/atlas-lean/blob/2a033dbc2f79f08689a2aa3aa3154b37f602fb21/graph/roadmap/Algebra/divisibility-and-gcd/extracting-the-gcd-of-a-finite-family/common-divisors.md)

## Sources

- Bliss–Fulan–Lovett–Sommars, as recalled in Andrzej Nowicki, [*Strong divisibility and lcm-sequences*](https://arxiv.org/pdf/1310.2416v1), arXiv:1310.2416v1 (9 October 2013), §1, Theorem 1.3, p. 3. Nowicki gives the gcd-domain statement. Published in *American Mathematical Monthly* 122 (2015), 958–966, [doi:10.4169/amer.math.monthly.122.10.958](https://doi.org/10.4169/amer.math.monthly.122.10.958).
