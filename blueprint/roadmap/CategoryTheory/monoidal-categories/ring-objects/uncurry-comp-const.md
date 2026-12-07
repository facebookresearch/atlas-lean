# Uncurry comp const

A generalized element `r : T ⟶ R` gives the function `x ↦ r` with parameters `T`:
`uncurry (r ≫ const X R) = snd X T ≫ r`.
