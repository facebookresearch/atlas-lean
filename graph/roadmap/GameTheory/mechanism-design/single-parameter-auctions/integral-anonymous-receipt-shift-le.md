# Anonymous-price receipts after shifting the quantile cuts

Let `n + 1` independent
buyers have probability laws: a special buyer `μ₀` and buyers `i + 1` with `valueLaw (r i)`,
where each `r i` is continuous and concave on `[0, 1]`, `r i 0 ≥ 0`, nondecreasing on `[0, aᵢ]`,
linear from `(aᵢ, r i aᵢ)` to `(1, 0)` with `0 < aᵢ < 1`, and `aᵢ < r i aᵢ` (monopoly price `r i
aᵢ / aᵢ > 1`). Let the cuts satisfy `0 ≤ zᵢ ≤ aᵢ` and `r₀ + ∑ᵢ r i zᵢ = 1` with `r₀ ≥ 1/2`. Let
`T ⊆ (1, ∞)` be a set of prices such that every cut sells at every `p ∈ T` (`p zᵢ ≤ r i zᵢ`) and
`T` contains the monopoly price `r i aᵢ / aᵢ` of every buyer with `zᵢ < aᵢ`. For the old and new
special probability laws assume the left CDFs `μ₀((-∞, p)) = p / (p + r₀)` and `ν₀((-∞, p)) = p
/ (p + 1)` at the prices `p ∈ T` only. If the original instance earns at most `1` at every price
of `T`, then at every `p ∈ T` the instance with `ν₀` and the shifted curves `shift (r i) aᵢ zᵢ`
earns at most what the original earns at `p`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, Lemma 8, Analysis III, Case II, and Lemma 29 (Appendix C.3). The source proves this for `T = (1, θ]` with the cuts and `θ` of its Algorithm 4; the statement for a general price set `T` is derived here.
