# Proximity ZScore univ eq none

When `C` and `T` are both the entire vertex set `Finset.univ`, every degree-matched draw must
also return `(Finset.univ, Finset.univ)`, so every reference proximity is `0`, `σ_r = 0`, and no
z-score is computed (`proximityZScore = none`).
