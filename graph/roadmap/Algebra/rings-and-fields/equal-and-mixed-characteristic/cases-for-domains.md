# Proof by characteristic cases for an integral domain

Let $D$ be an integral domain, that is, a nonzero commutative ring with identity and no zero divisors. Fix an assertion $P$. Suppose that

1. for every prime $p$, $\operatorname{char}(D)=p$ implies $P$;
2. a unital $\mathbb Q$-algebra structure on $D$ implies $P$; and
3. for every prime $p$, if $D$ has characteristic zero and some proper quotient of $D$ has characteristic $p$, then $P$.

Then $P$ holds. In the first case it is the domain itself that has prime characteristic; in the third it is a quotient of the domain.

## Related results

- [A positive characteristic of an integral domain is prime](https://github.com/facebookresearch/atlas-lean/blob/b415e207de8646d11c350e4037de67ec95d97624/graph/roadmap/Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-of-an-integral-domain.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 1, “The characteristic of a field,” pp. 8–9, Cases 1 and 2, for the characteristic of a field and its prime subfield. The field argument, not the narrower terminology for general rings in §1.4, is intended.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [§10.160](https://stacks.math.columbia.edu/tag/0323), the three cases following Definition 10.160.4, comparing a complete local ring with its residue field. the pinned domain criterion does not assume locality or completeness.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [split_by_characteristic_domain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/MixedCharZero.lean#L346 "split_by_characteristic_domain").
