# Sum factorizable Library replace suffix

Let `φp` and `φs` map prefixes and suffixes into a common real inner-product space `V` (a
normed additive commutative group), and let the real score `f` satisfy
`f (Fin.append x y) = ⟪φp x, φs y⟫_ℝ` for every prefix `x` and every suffix `y`. Replacing one
suffix `y₀ ∈ Y` of a factorizable library by a suffix `y₁` that is none of its other suffixes
(`y₁ = y₀` is allowed) changes the total score by one inner product of the running sum of the
prefix features with the change `φs y₁ - φs y₀` of the suffix feature, whatever the `#X` library
members that change.
