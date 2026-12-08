# Threshold price

**Threshold price** for the virtual-value cutoff `τ`: if some value `v ∈ [0, h i]` has virtual
score `score f h hf1 i v` (Myerson's virtual value on the support) at least `τ`, the infimum of
those values; otherwise `h i + 1`, which exceeds every value in the support, so bidder `i` is
skipped. For continuous positive densities with nondecreasing virtual values the infimum is the
least such value (`thresholdPrice_le_iff`).
