# Reduction of the product formula to one measure

Let `m ≥ 2` be an integer, let `a < σ`
be real numbers, let `I` be the inverse Mellin transform of `(s - a)^{-m}` along `Re s = σ`, and
let `μ_0, …, μ_n` be positive measures on `(0, ∞)` with `∫ t^{-σ} dμ_i(t) < ∞` for each `i`. Let
`J` be the function attached to them by the inverse Mellin transform of a product of transforms,
fix an index `j` and put `K_j(y) = ∫ I(y t) dμ_j(t)` for `y > 0`. Then, for every `x > 0`,

$$J(x) = \int K_j\Bigl(x \prod_{i \ne j} t_i\Bigr) \prod_{i \ne j} d\mu_i(t_i).$$

Here the `μ_i` are measures `μ i` on `ℝ` restricted to `Ioi 0`, `J(x)` is
`mellinInv σ (fun s => (∏ i, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ i) * ((s - a) ^ m)⁻¹) x`, `I(x)` is
`mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x`, and the indices other than `j` are `j.succAbove i`
for `i : Fin n`.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, the proof of Lemme 3 (p. 316): "Grâce au théorème de Fubini on se ramène alors au cas où `r` est égal à `1`".
