# Log ratio

For real loadings on finite output and factor sets, with at least one output, let
`μ = softmax (W *ᵥ z)` at a fixed score vector `z`. For any outputs `g, h`, their log-ratio
`log (μ g / μ h)` is the dot product of the row difference `W g - W h` with `z`.
