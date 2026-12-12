# Exists is Choice value ge

For a truthful table `τ` individually rational against `out`, and nonnegative weights
`hprior : ∀ t, 0 ≤ prior t`, `τ` is a choice from `menuWithOutside τ out`, whose cardinality is
at most `Fintype.card T + 1`. There exists a choice `σ` from that same menu which pointwise
maximizes `score` among all its utility-maximizing choices and satisfies
`designerValue prior score τ ≤ designerValue prior score σ`.
The inequality uses nonnegative weights, not normalization; signed weights need not preserve it.
