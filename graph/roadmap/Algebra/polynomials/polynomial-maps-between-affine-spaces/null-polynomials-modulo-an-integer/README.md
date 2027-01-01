# Null polynomials and polynomial functions modulo an integer

Fix $n\geq2$. Two polynomials over $\mathbb Z/n\mathbb Z$ may have different coefficients and still agree at every residue. Their difference is then a null polynomial. The least degree at which a **monic** null polynomial occurs is governed by divisibility of a factorial. A sequence of factorial gcds describes the other basic null polynomials and lets one count functions without counting different representatives twice.

## Vanishing and its degree bounds

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Least degree of a monic null polynomial](factorial-threshold.md)
- [Vanishing on consecutive residues annihilates every coefficient after factorial scaling](consecutive-residues.md)
- [Rising factorial values are divisible by the length factorial](rising-factorial-divisibility.md) — The binomial coefficient gives the integer quotient before reduction modulo the modulus.
- [Alternating evaluations extract a factorial-scaled coefficient](alternating-evaluations-coefficient.md) — A signed binomial sum of values isolates the coefficient at the degree bound after multiplication by its factorial.

## Factorials and units

- [The product of $d$ consecutive nonnegative integers is divisible by $d!$](rising-product-divisibility.md)
- [When a factorial is coprime to a modulus](factorial-coprimality.md)
- [A residue is a unit exactly when its representative is coprime to the modulus](unit-residue-criterion.md)

## Describing every null polynomial

- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)
- [Consecutive-factor products attain the two least degrees for null polynomials](basic-null-polynomials.md)
- [Unique expansion of a null polynomial in the basic null polynomials](unique-expansion.md)
- [Endpoints of the factorial gcd sequence](factorial-gcd-endpoints.md) — locates the first nontrivial gcd and the first gcd equal to the modulus.
- [A factorial gcd first occurs at its own factorial threshold](factorial-gcd-first-occurrence.md) — determines the left endpoint of the constant interval containing a given index.
- [A factorial gcd jumps exactly at a fixed point of the threshold map](factorial-gcd-jumps.md) — tests a candidate degree by comparing two consecutive gcds.
- [Scaled lifts identify polynomial multiplier classes](scaled-multiplier-lifts.md) — scale coefficient classes into the original residue ring without losing degree.
- [Extracting one bounded block from a null polynomial](extract-basic-null-block.md) — divide a null remainder by the next basic factor using the smaller coefficient modulus.

## Counting functions rather than representatives

- [Counting polynomial functions using the factorial degrees](counting-by-degree.md)
- [The number of polynomial functions is multiplicative in coprime moduli](coprime-moduli.md)
- [Counting polynomial functions modulo a prime power](prime-power-count.md)
- [Polynomial functions modulo ninety](modulus-ninety.md)
- [Polynomial functions on a product ring split by coordinates](product-ring-polynomial-functions.md) — Each output coordinate is a polynomial function of the corresponding input coordinate alone.
- [The Chinese remainder map transports polynomial functions](crt-transport-of-polynomial-functions.md) — Changing coordinates by the residue-ring isomorphism preserves polynomial representability in both directions.
- [Factorial degrees for a prime-power modulus](prime-power-factorial-degrees.md) — the factorial degrees are exactly the positive multiples of the prime up to the top threshold.
- [Counting bounded null polynomials modulo a prime power](prime-power-bounded-null-count.md) — count the degree-bounded kernel of polynomial evaluation using factorial valuations.
- [Factorial valuation deficits sum to the prime-power thresholds](prime-power-threshold-sum.md) — convert the exponent obtained from the bounded-degree count into a sum over all levels.
- [Factorial degrees and multipliers modulo ninety](modulus-ninety-factorial-data.md) — Computes the four degree–multiplier pairs from the factorial gcds.
- [Counting null polynomials of degree less than six modulo ninety](modulus-ninety-bounded-null-count.md) — Counts the remainders that induce the zero function.
- [Every polynomial function has a representative below the factorial threshold](bounded-polynomial-representatives.md) — Division by a monic null polynomial gives a bounded representative without changing the induced function.
- [Counting null polynomials below the factorial threshold](bounded-null-polynomial-count.md) — The bounded multipliers in the unique expansion give the size of the evaluation kernel.

## Related results

- [Binomial polynomials form an integral basis in one variable](../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/binomial-rings-and-integer-valued-polynomials/binomial-polynomial-basis.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §1 and §1.1, pp. 2–4, for the definitions and conventions; §§2.1–2.3.1, pp. 4–12, especially Theorems 2, 5 and 8, Corollary 9, and Proposition 11.
