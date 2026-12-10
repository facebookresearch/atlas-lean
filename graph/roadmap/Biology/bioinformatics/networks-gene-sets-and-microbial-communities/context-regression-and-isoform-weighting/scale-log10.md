# Scale Log10

For raw `x > 0` and log-scale percentiles `q05 < q95`, return
`(log₁₀(x) − q05) / (q95 − q05)` without clipping.
