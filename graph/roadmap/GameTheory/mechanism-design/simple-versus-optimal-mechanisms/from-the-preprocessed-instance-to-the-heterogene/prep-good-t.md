# Prep good T

For `s ⊆ t`, `0 < ε < 1`, curves `rr i` (`i ∈ s`) concave and continuous on `[0, 1]` with
`rr i 0 ≥ 0`, `rr i 1 ≥ 0`, `sellQuantile (rr i) x < 1` (`x > 1`), `∑ i ∈ t, buyerPot (rr i) x ≤
R x` (`x > 1`), and `0 < virtualQuantile (rr i) (1 + ε) < 1` with strict chord `(1 + ε) * a < rr
i a`, `prepStateT s rr ε` satisfies `GoodT (fun i => segV (rr i) (1 + ε) (Rinv ε)) (slackParam ε
(prepPot s rr ε))`.
