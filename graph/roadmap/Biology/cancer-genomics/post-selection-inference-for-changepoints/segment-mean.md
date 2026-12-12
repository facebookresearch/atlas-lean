# Segment Mean

The sample mean `ȳ_{a:c} = (c - a + 1)⁻¹ ∑_{i=a}^{c} y_i` of `y : Fin n → ℝ` over the
positions `a, …, c`, numbered from `1`: position `i` is the coordinate `y ⟨i - 1, _⟩`, so the sum
runs over the coordinates `j` with `a ≤ j + 1 ≤ c`. It is meant for `1 ≤ a ≤ c ≤ n`.
