# Sum factorizable Library replace prefix

Let `φp` and `φs` map prefixes and suffixes into a common real inner-product space `V` (a
normed additive commutative group), and let the real score `f` satisfy
`f (Fin.append x y) = ⟪φp x, φs y⟫_ℝ` for every prefix `x` and every suffix `y`. Replacing one
prefix `x₀ ∈ X` of a factorizable library by a prefix `x₁` that is none of its other prefixes
(`x₁ = x₀` is allowed) changes the total score by one inner product of the change
`φp x₁ - φp x₀` of the prefix feature with the running sum of the suffix features, whatever the
`#Y` library members that change.
