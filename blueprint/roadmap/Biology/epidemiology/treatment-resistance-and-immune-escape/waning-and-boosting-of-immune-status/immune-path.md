# Immune Path

Right-continuous immune trajectory driven by the exposure count. Between arrivals it
follows the waning flow from the last post-exposure state. Mathlib's count returns `0` on
infinite arrival sets; this supplies a totalized value on the null event of explosion.
