# Path Probability

The real number `(z * μ_r / (μ_c + z * μ_r)) * ∏ j ∈ Finset.range (i - 1),
(z - j - 1) * μ_r / (μ_c + 2 * (z - j - 1) * μ_r)` for natural numbers `z` and `i`
and reals `μ_r` and `μ_c`, where `i - 1` and `z - j - 1` are truncated subtractions
of natural numbers, so that the product is empty for `i ≤ 1`, and a division by zero
gives zero. For `z ≥ 2`, `2 ≤ i ≤ z` and positive rates it is the `P_{S,i}` of the
sources.

## Sources

- A. Force et al., "Preservation of duplicate genes by complementary, degenerative mutations", Genetics 151 (1999), 1531–1545, https://doi.org/10.1093/genetics/151.4.1531; M. Lynch and A. Force, "The probability of duplicate gene preservation by subfunctionalization", Genetics 154 (2000), 459–473, https://doi.org/10.1093/genetics/154.1.459.
