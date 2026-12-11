# Cusum

The CUSUM statistic
`g_{(s,b,e)}ᵀ y = √(1 / (1 / (e - b) + 1 / (b + 1 - s))) (ȳ_{(b+1):e} - ȳ_{s:b})` of the split
of the segment `{s, …, e}` after position `b`, where `ȳ` is `segmentMean`. It is meant for
`1 ≤ s ≤ b < e ≤ n`.
