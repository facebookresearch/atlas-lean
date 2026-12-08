# Immune Path

Immune trajectory driven by the exposure count. Between arrivals it follows the waning
flow from the last post-exposure state. `PoissonProcess.count` (MathlibExt) returns `0` on
infinite arrival sets; this supplies a totalized value on the explosion event.
