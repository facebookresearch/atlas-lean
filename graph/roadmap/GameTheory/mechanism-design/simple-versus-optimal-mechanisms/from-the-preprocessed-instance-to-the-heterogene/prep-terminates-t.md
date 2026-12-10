# Prep terminates T

For `s ⊆ t`, `0 < ε < 1`, `0 < Ds`, curves `rr i` (`i ∈ s`) concave and continuous on `[0,
1]` with `rr i 0 ≥ 0`, `rr i 1 ≥ 0`, `sellQuantile (rr i) x < 1` (`x > 1`), `∑ i ∈ t, buyerPot
(rr i) x ≤ R x` (`x > 1`), and `0 < virtualQuantile (rr i) (1 + ε) < 1` with `(1 + ε) *
virtualQuantile (rr i) (1 + ε) < rr i (virtualQuantile (rr i) (1 + ε))`, iterating `stepGT hDs`
from `prepStateT s rr ε` reaches an empty active set in finitely many steps `N`, and its cutoff
`γ` satisfies `R γ = R (Rinv (slackParam ε (prepPot s rr ε))) + potTotalT (fun i => segV (rr i)
(1 + ε) (Rinv ε)) (prepStateT s rr ε)`.
