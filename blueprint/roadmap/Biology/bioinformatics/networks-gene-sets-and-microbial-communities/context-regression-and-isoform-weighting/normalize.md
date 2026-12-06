# Normalize

At site type `t`, return `x` for an encoded feature, `q(t).scale x` for a linear feature,
or `q(t).scale (log₁₀ x)` for a log feature with raw `x > 0`. Here `q.scale y` is
`(y − q05) / (q95 − q05)`, with no clipping.
