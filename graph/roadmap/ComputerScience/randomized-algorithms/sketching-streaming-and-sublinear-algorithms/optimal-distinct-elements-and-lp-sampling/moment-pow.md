# Moment

For an integer vector `x` of length `n` and a real exponent `p`, sum `|xᵢ|ᵖ` over
all coordinates, taking `a⁰ = 1` even for `a = 0`, and `0ᵖ = 0` for `p ≠ 0`. At `p = 0` this counts
every coordinate, not just the nonzero ones. Jowhari, Sağlam and Tardos (PODS 2011, arXiv:1012.4889,
§1, Definition 1) use the norm-power `‖x‖ₚᵖ` for `p > 0`; their sampler at zero samples uniformly
from the nonzero coordinates.
