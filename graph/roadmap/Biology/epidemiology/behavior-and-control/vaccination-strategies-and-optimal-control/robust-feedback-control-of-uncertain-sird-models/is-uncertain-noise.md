# Random rates of the uncertain SIRD model

For a measure `P` on `Ω`, bounds `B` and
random rate sequences `δ v d : ℕ → Ω → ℝ`, `IsUncertainNoise P B δ v d` asks that every
`δ k`, `v k` and `d k` be measurable; that for every day `k`, almost surely
`δ k ∈ [0, B.δmax]`, `v k ∈ [B.vmin, B.vmax]` and `d k ∈ [0, B.dmax]`; that the daily triples
`(δ k, v k, d k)` be mutually independent over days; that for every day `k` the three
variables `δ k`, `v k`, `d k` be mutually independent; and that `δ k`, `v k`, `d k` have the
laws of `δ 0`, `v 0`, `d 0` for every `k`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Section 2.1. https://doi.org/10.48550/arXiv.2011.00790
