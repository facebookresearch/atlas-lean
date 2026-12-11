# Linear Hom Add neg

For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, pointwise negation is a right additive
inverse: `lift (𝟙 _) (linearHomNeg M N) ≫ linearHomAdd M N = toUnit _ ≫ zero`.
