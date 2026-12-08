# Correctness and cost of the banded edit distance

For lists `s` and `t` over a type whose
Boolean equality test agrees with equality and for every `d ∈ ℕ`, the banded edit distance
algorithm with band `d` returns `min(D, d + 1)`, where `D` is the unit-cost edit distance of `s`
and `t`, and charges exactly `(|s| + 1)(2 d + 1)` operations.

## Sources

- K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*, Bioinformatics 27(4) (2011), 464–470, Section 2.2, which states that a diagonal band of width `2 d + 1` of the dynamic-programming matrix suffices, in `O(d ℓ)` time.
