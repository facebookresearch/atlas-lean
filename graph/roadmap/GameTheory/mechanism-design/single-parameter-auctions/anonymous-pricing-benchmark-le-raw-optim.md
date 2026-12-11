# The Bulow–Klemperer comparison with anonymous pricing, for raw-regular laws

Let `n`
bidders have independent values from a law `ν` on `[0, ∞)` with a concave raw revenue curve. The
supremum of expected receipts at common prices `c ≥ 0` (ties buy) is at most the supremum of
expected payments over `IsRawAdmissible ν n`. That supremum is at most the expected revenue of
the no-reserve second-price auction with one more independent bidder from the same law. The
comparison uses `ℝ≥0∞` and `ENNReal.ofReal` of each payment integral. It is not a comparison at
each profile; it neither asserts strictness nor requires attainment, a density or a finite mean.

## Sources

- Bulow and Klemperer, *American Economic Review* 86(1) (1996), Section II; Roughgarden, CS364A, Fall 2013, Lecture 6, Theorem 4.1, for the economic upper comparison. The raw-law form is `raw_bulowKlemperer`. The lower comparison is this library's common-price inclusion.
