# Has Contact Interval Profile

A contact-interval profile: `Ŝ = h` on `[a, b]`; `μ` has the infection density
`(Λ - h + dS * h'') / η` on `(a, b)` (`HasInfectionDensity`); on `[0, a) ∪ (b, L]`,
`Ŝ < h` and `μ` vanishes. If `0 < a`, then `Ŝ` is `C²` on `[0, a]` with
`-dS * Ŝ'' = Λ - Ŝ` on `(0, a)` and `Ŝ' 0 = 0`; if `b < L`, then `Ŝ` is `C²` on
`[b, L]` with `-dS * Ŝ'' = Λ - Ŝ` on `(b, L)` and `Ŝ' L = 0`. Endpoint derivatives
are taken within `[0, L]`.
