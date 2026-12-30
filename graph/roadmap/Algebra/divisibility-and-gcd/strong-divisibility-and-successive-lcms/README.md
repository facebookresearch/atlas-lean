# Recovering a strong divisibility sequence from successive least common multiples

The lcm of the first $n$ terms records the common multiples of that prefix. For a strong divisibility sequence, dividing consecutive prefix lcms isolates the factor indexed by $n$. Multiplying those factors over **divisors** of $n$ reconstructs the original term up to a unit.

- [The gcd of two positive indices](gcd-of-positive-indices.md)
- [Strong divisibility in a gcd-domain](gcd-of-sequence-terms.md)
- [A finite lcm from complementary divisors](finite-lcm-from-complementary-divisors.md)
- [The least multiplier when appending a term](least-multiplier-when-appending-a-term.md)
- [Successive quotients of prefix least common multiples](prefix-lcm-quotients.md)
- [The unique divisor factors of a strong divisibility sequence](unique-divisor-factors.md)
- [Positive divisors of a natural number](positive-divisors-of-a-natural-number.md)
- [Gcd monoid structure](gcd-monoid.md)
- [Product over a finite set difference](product-over-a-set-difference.md)
- [Extracting a common factor from a gcd](extracting-a-common-factor-from-a-gcd.md)
- [Unit gcd and relative primality](unit-gcd-and-relative-primality.md)
- [A gcd with a product divides the product of the gcds](gcd-with-a-product.md)
- [Extending a factorization from proper divisors](extending-a-factorization-from-proper-divisors.md)
- [Relative primality at incomparable divisor indices](incomparable-indices.md)
- [The prefix lcm criterion for strong divisibility](reconstruction.md)
- [Cyclotomic polynomials as successive monic lcm quotients](cyclotomic-quotients.md)

## Related results

- [Common divisors of a finite family](https://github.com/facebookresearch/atlas-lean/blob/2a033dbc2f79f08689a2aa3aa3154b37f602fb21/graph/roadmap/Algebra/divisibility-and-gcd/extracting-the-gcd-of-a-finite-family/common-divisors.md)
- [Testing common multiples of a finite family](https://github.com/facebookresearch/atlas-lean/blob/1bba98a7ba73da6e8b99576cc09c9e87f14a0735/graph/roadmap/Algebra/divisibility-and-gcd/finite-lcms-and-rational-denominators/common-multiples.md)
- [the natural-number predicate in Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/DvdSequence.lean#L80-L82) (an analogous predicate with natural-number indices and values, allowing zero in both).

## Sources

- Andrzej Nowicki, [*Strong divisibility and lcm-sequences*](https://arxiv.org/pdf/1310.2416v1), arXiv:1310.2416v1 (9 October 2013), §§1–2, pp. 2–5. Theorems 1.2–1.3 are due to Bliss–Fulan–Lovett–Sommars as recalled in Nowicki; the prefix-lcm criterion is Nowicki’s Theorem 2.1; Corollary 2.2 is Ordowski’s observation as presented there. Published in *American Mathematical Monthly* 122 (2015), 958–966, [doi:10.4169/amer.math.monthly.122.10.958](https://doi.org/10.4169/amer.math.monthly.122.10.958).
