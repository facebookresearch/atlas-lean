# Is Volterra Solution

`x = (S, F)` solves the Volterra system on `[0, ∞)`: `x` is càdlàg on `[0, ∞)`, with
`S(t) ∈ [0, 1]` and `F(t) ≥ 0`, `F` integrable on every `[0, T]`, and for `t ≥ 0`
`S(t) = ∫ γ(e, t) exp(-∫₀ᵗ γ(e, r) F(r) dr) dμ₀(e)
  + ∫₀ᵗ (∫ γ(e, t - s) exp(-∫ₛᵗ γ(e, r - s) F(r) dr) dμ(e)) S(s) F(s) ds` and
`F(t) = ∫ λ(e, t) dμ₀(e) + ∫₀ᵗ (∫ λ(e, t - s) dμ(e)) S(s) F(s) ds`, where `μ₀` is the law of the
initial profiles and `μ` that of the post-infection profiles. Values at negative times play no
role. Forien and Pardoux (Theorem 5) prove that the system has a unique càdlàg solution, and that
every solution has these bounds.
