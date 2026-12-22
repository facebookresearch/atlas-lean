# Maximal statistical-parity bias

For a task metric `d : V → V → ℝ` on a finite set of
individuals and weight vectors `S T : V → ℝ`, `maximalBias d S T` is the supremum, over all
binary randomized classifiers `M : V → Fin 2 → ℝ` that are individually fair with respect to
`d` (`IsLipschitzFair d M`: every row a probability distribution on `Fin 2` and
`tvDist (M x) (M y) ≤ d x y`), of the difference `(S ᵥ* Matrix.of M) 0 - (T ᵥ* Matrix.of M) 0`
between the weighted outcome-`0` masses under `S` and `T` — probabilities of outcome `0` when
`S` and `T` are probability distributions — that is of
`∑ x, S x * M x 0 - ∑ x, T x * M x 0`. This is the bias `bias_{D_tv, d}(S, T)` of Dwork et al.
(2012), Definition 3.2. For a nonnegative `d` the family is nonempty (it contains the
constant classifiers), and for probability distributions `S` and `T` it is bounded above by
`1` and the supremum is the quantity the paper writes as a maximum (attainment is not proved
here); boundedness for general weights is not proved here. When some `d x y < 0` no classifier
is individually fair
and the value is the junk value `sSup ∅ = 0`.
