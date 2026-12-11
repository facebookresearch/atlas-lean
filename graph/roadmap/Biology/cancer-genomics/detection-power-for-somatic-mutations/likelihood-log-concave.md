# Theorem 2 (concavity and unique maximizer)

Fix `θh ∈ [0, 1]` and a strand bias `β`, and
let `q₁ ∈ [0, 1]` and the purity `α ∈ (0, 1]`. Suppose

1. the healthy-sample likelihood `∏ᵢ P(Z^h_i | θh, β)` is positive;
2. the set `I = {θc ∈ [0, 1] | P(Z^t_j | θh, θc, β) > 0 for all j}` is nonempty;
3. some tumour read pair `j₀` has `π > 0`, `τ > 0` and `p s(β) ≠ a / 3`, so that its factor is not
   constant in `θc`.

Then `I` is an interval (convex), `θc ↦ log L(θh, θc, β | Z^h, Z^t)` is strictly concave on `I`,
the likelihood is log-concave on all of `[0, 1]` in the multiplicative form
`L(x) ^ (1 - t) L(y) ^ t ≤ L((1 - t) x + t y)` (`t ∈ [0, 1]`; this is the concavity of the
extended-valued `log L`, which is `-∞` off `I`), and `θc ↦ L(θh, θc, β | Z^h, Z^t)` has exactly one
maximizer `θ̂c` on `[0, 1]`; with `θh = 0` and `β = 1/2` this is the estimate of Eq. (6).

## Sources

- Köster et al., Genome Biology 21 (2020), 98, "Estimating allele frequencies for somatic tumor variants", Eqs. (6)–(7) and Theorem 2.
