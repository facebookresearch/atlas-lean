# Total log-proportional infectiousness of the hinge model

Let
`v = logViralLoad t₀ tp vp tf` be the hinge model of log viral load through the control points
`(t₀, 3)`, `(tp, vp)` and `(tf, 6)`, with `t₀ < tp < tf` and `vp > 6`. The log-proportional
infectiousness `t ↦ (v t - 6)₊ = max (v t - 6) 0` is integrable over `ℝ`, and its integral is the
area of a triangle of height `vp - 6` over the infectious window `(a₆, tf)`,
`a₆ = t₀ + 3 * (tp - t₀) / (vp - 3)`:

`∫ (v t - 6)₊ dt = (vp - 6) / 2 * ((vp - 6) * (tp - t₀) / (vp - 3) + (tf - tp))`.

D. B. Larremore et al., Science Advances 7 (2021), eabd5393, Materials and Methods, “Viral loads”
and “Infectiousness”.
