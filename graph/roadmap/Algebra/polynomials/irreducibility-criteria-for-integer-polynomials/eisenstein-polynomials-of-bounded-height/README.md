# Counting Eisenstein polynomials of bounded height

How often does Eisenstein’s criterion apply in an integer coefficient box? A single polynomial can qualify at several primes. The sieve counts it once. Fixing the leading coefficient at one gives a different main term from allowing it to vary. Both results are for fixed degree $d\ge2$, and the quadratic errors are stated separately.

## What is being counted

- [A height box with prescribed leading coefficients](height-box-with-prescribed-leading-coefficients.md)
- [The prime witness set of an integer polynomial](prime-witness-set-of-an-integer-polynomial.md)
- [The two coefficient boxes for counting Eisenstein polynomials](coefficient-boxes.md)
- [Partitioning a height box by the least witness](partitioning-a-height-box-by-the-least-witness.md)
- [Divisibility classes for the coefficient sieve](divisibility-classes.md)

## Counting a single class

- [Positive multiples up to a bound](positive-multiples-up-to-a-bound.md)
- [Squarefree divisors as products of distinct primes](squarefree-divisors-as-products-of-distinct-primes.md)
- [Uniform count of coprime integers in a symmetric interval](uniform-count-of-coprime-integers-in-a-symmetric-interval.md)
- [The count in a monic divisibility class](monic-class-count.md)
- [The count in a divisibility class with variable leading coefficient](general-class-count.md)

## Putting the primes together

- [Möbius inclusion–exclusion counts each polynomial once](sieving-over-witnesses.md)
- [Finite products of the Eisenstein sieve factors](finite-products-of-the-eisenstein-sieve-factors.md)
- [A tail bound for the Eisenstein sieve weights](tail-bound-for-the-eisenstein-sieve-weights.md)
- [Euler products for the two Eisenstein counting constants](euler-factors.md)
- [The sieve error sum at and above degree two](summed-error.md)

## The two height asymptotics

- [The asymptotic count of monic Eisenstein polynomials](monic-eisenstein-count.md)
- [The asymptotic count of Eisenstein polynomials without a monicity constraint](all-eisenstein-count.md)

## Related results

- [Undergraduate ring theory: a reading guide](../../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §8, for Eisenstein’s coefficient test.
- [Dumas irreducibility criterion](../irreducible-of-dumas-padic-criterion.md)

## Sources for the coprime count

The symmetric interval count uses the [Möbius count of coprime elements](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/moebius-coprime-count/card-filter-coprime-eq-sum-moebius-multi.md) on the positive half and accounts for zero separately. The squarefree divisors determine how many rounding errors enter the estimate.

- R. Heyman and I. E. Shparlinski, *On the Number of Eisenstein Polynomials of Bounded Height*, Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156, arXiv:1302.6094v1 (not read; unverified).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `ArithmeticFunction.abs_moebius` for the absolute weight of a divisor and `Finset.card_powerset` for the number of subsets of a finite set.

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §1, pp. 1–2, Theorems 1–2; §§2–3, pp. 3–6, Lemmas 3–5; §§4–5, pp. 6–8, the two inclusion–exclusion arguments and Euler products.
