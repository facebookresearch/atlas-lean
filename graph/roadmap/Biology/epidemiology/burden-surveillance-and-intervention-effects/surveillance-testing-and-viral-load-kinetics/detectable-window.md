# Detectable window of the hinge model of log viral load

Let `v = logViralLoad t₀ tp vp tf`
be the hinge model of log viral load through the control points `(t₀, 3)`, `(tp, vp)` and
`(tf, 6)`, with `t₀ < tp < tf` and `vp > 6`, and let `3 ≤ ℓ < vp`. For a test with limit of
detection `10 ^ ℓ`, the detectable window `{t ≥ t₀ | v t ≥ ℓ}` is the closed interval
`[aℓ, bℓ]`, where

* `aℓ = t₀ + (ℓ - 3) * (tp - t₀) / (vp - 3)` and
* `bℓ = tp + (vp - ℓ) * (tf - tp) / (vp - 6)`,

and the set `{t ≥ t₀ | v t > ℓ}` of the times at which the viral load exceeds the limit of
detection, the source's rule for a positive test, is the open interval `(aℓ, bℓ)`.

D. B. Larremore et al., Science Advances 7 (2021), eabd5393, Materials and Methods, “Viral loads”
and “Testing, isolation, and sample-to-answer turnaround times”.
