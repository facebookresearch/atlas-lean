# Infectious window of the hinge model of log viral load, and its detection

Let
`v = logViralLoad t₀ tp vp tf` be the hinge model of log viral load through the control points
`(t₀, 3)`, `(tp, vp)` and `(tf, 6)`, with `t₀ < tp < tf` and `vp > 6`, and let `3 ≤ ℓ < vp`. A
person is infectious while `v t > 6`, and the infectious window `{t | v t > 6}` is the open
interval `(a₆, tf)`, where `a₆ = t₀ + 3 * (tp - t₀) / (vp - 3)`. It is contained in the
detectable window `{t ≥ t₀ | v t ≥ ℓ}` of a test with limit of detection `10 ^ ℓ`, which is the
interval `[aℓ, bℓ]` with `aℓ = t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3)` and
`bℓ = tp + (vp - ℓ) * (tf - tp) / (vp - 6)` (`detectable_window`), if and only if `ℓ ≤ 6`, and it
is contained in the set `{t ≥ t₀ | v t > ℓ} = (aℓ, bℓ)` of the times at which the viral load
exceeds the limit of detection if and only if `ℓ ≤ 6` as well. Moreover
`a₆ - aℓ = (6 - ℓ) * (tp - t₀) / (vp - 3)`: a test with limit of detection at most `10⁶` detects
the infection at every infectious time, and its window opens that many days before infectiousness
begins.

D. B. Larremore et al., Science Advances 7 (2021), eabd5393, Materials and Methods, “Viral
loads”, “Infectiousness” and “Testing, isolation, and sample-to-answer turnaround times”.
