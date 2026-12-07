# Shifting a vertical line to an indented path

Let `c < σ` and `η, η' > 0` be real numbers,
let `Δ` be the indented path with apex `c` (oriented upwards: the half-line from `c - i∞` to
`c - iη'`, the segments `c - iη' → c - η - iη' → c - η + iη' → c + iη'`, and the half-line from
`c + iη'` to `c + i∞`), and let `R₀ = [c - η, σ] × [-η', η']`. Let `f` be complex differentiable on
the region `{c ≤ Re s ≤ σ, |Im s| ≥ η'}` (for instance holomorphic on an open set containing it),
continuous on the boundary of `R₀`, integrable on the line `Re s = σ` and on the half-lines
`{c + it : |t| ≥ η'}`, and such that `sup_{c ≤ x ≤ σ} |f(x ± iT)| → 0` as `T → ∞`. Then
`(2πi)⁻¹ ∫_{(σ)} f(s) ds = (2πi)⁻¹ ∫_Δ f(s) ds + (2πi)⁻¹ ∮_{∂R₀} f(s) ds`.

The integral over the line `Re s = σ` is `∫ f(σ + it) i dt`; `∫_Δ` is
`RectilinearRectangle.indentedPathIntegral` and `∮_{∂R₀}` is the boundary integral over the
rectangle with corners `c - η - iη'` and `σ + iη'`.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (the path `Δ` and the shift of the line of integration in the evaluation of `J(U)`).
