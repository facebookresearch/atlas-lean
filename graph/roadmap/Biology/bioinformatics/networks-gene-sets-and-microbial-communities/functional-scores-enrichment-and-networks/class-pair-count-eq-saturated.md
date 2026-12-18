# Class Pair Count eq saturated

For finite atoms `A`, positions `pos : A → X` in a pseudometric space, labels `ℓ : A → L`,
`δ : ℝ`, and `p : Sym2 L`, suppose `dist (pos x) (pos y) ≤ δ` whenever `x ≠ y`. Then
`classPairCount pos ℓ δ p = #{{x, y} | x ≠ y, {ℓ x, ℓ y} = p}`, counting unordered pairs.
Equality on `A` and `L` is decidable.
