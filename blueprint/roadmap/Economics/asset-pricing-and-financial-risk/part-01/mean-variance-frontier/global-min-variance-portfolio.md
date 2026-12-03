# Global minimum-variance weights

For a finite asset index type with decidable equality
and a real square covariance matrix `S`, normalize `S⁻¹ 1` by `C = 1ᵀ S⁻¹ 1`, where `1` is the
all-ones vector. The formula is total: it gives the zero vector when `C = 0`, including for an
empty asset set or a singular `S` (whose matrix inverse is zero). For a nonempty asset set and
positive definite `S`, `C > 0`.

See Robert C. Merton, *An Analytic Derivation of the Efficient Portfolio Frontier*, § II,
p. 1855, the minimum-variance weights following equation (13).
