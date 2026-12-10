# The reverse kernel trick

**The reverse kernel trick**, over any alphabet. Let `φp` and `φs` map prefixes and suffixes
into a common real inner-product space `V` (a normed additive commutative group). If the real
score `f` satisfies `f (Fin.append x y) = ⟪φp x, φs y⟫_ℝ` for every prefix `x` and every suffix
`y`, then the total score of a factorizable library is the inner product of the sum of the prefix
features with the sum of the suffix features:

`∑ z ∈ factorizableLibrary X Y, f z = ⟪∑ x ∈ X, φp x, ∑ y ∈ Y, φs y⟫_ℝ`.

Evaluating the right-hand side costs `#X + #Y` feature evaluations and one inner product, instead
of the `#X * #Y` evaluations of `f` on the library.
