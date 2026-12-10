# Sequential or does not return `tt` on a divergent first argument

`(λp q. ⊃ p tt q) Ω tt`
has no value, as the conditional first evaluates `Ω`; parallel or returns `tt` on the same
arguments (`evalPA_parallelOr_omega_tt`).
