# Reliability Weight

For finite variants and samples, `−log (∏ μ, (1 − Lμ(v))) / |M|`. For nonempty `M`, inputs in
`[0,1]`, and every `Lμ(v) < 1`, this is the normalized score of Reiter et al., equation (5) (used
as the conflict-graph vertex weight in the source). The total real formula returns zero when `M` is
empty or some `Lμ(v) = 1`.
