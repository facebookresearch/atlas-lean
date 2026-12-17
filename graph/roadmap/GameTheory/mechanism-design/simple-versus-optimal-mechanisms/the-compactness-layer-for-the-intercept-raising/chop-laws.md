# Chop Laws

The probability-measure family at parameters `x : Fin n → ℝ × ℝ`, setting buyer `0` to
`valueLawPM (fun q => (r₀ + ∑ i, (x i).2) * (1 - q))` and buyer `i.succ` to `valueLawPM
(hullChop (r i) (a i) (x i).1 (x i).2)`.
