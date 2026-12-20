# Second-moment matrix of the marginal scores

For natural numbers `N`, `M`, a real number `h²` and a real `N × M` genotype matrix `X` with
[in-sample LD matrix](ld-matrix.md) `R`, define the real `M × M` matrix

`V = (h² / M) R² + ((1 - h²) / N) R`,

with the convention `x / 0 = 0` (`V = 0` when `N = 0`, since then `R = 0`).
