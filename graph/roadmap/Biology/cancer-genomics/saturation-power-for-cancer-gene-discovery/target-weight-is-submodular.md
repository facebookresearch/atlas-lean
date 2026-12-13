# Target Weight is Submodular

If `-w j ≤ p j` at every sample, the target score is submodular: for `S ⊆ T` and `g ∉ T`,
the gain from adding `g` to `T` is at most the gain from adding it to `S`. No separate sign
assumption on `p` is needed: a newly shared sample loses precisely `w j + p j ≥ 0`.
