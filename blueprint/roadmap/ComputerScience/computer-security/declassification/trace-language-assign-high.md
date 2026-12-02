# Terminating trace language of a high assignment

If `Γ x = true`, then the standalone
IMP assignment of `e` to `x`, marked or unmarked, has just the complete trace `[.terminate]`
from the low class represented by `low₀`. This theorem describes the complete trace; the separate
one-step silence result follows from `ObservationConfig.tr_assign`.
