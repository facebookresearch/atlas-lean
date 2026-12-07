# Exact Counter card le

Suppose `m + 1 < k` and there are `s > 0` blocks of `k` counters each. The exact fallback
counter has `m + 1` possible states, and their number is at most `2 ^ (s * k * registerBits m)`.
Here `registerBits m = 1 + ⌈log₂ (1 + ⌈log₂ (m + 1)⌉)⌉` is the padded bit allowance per
scheduled register. The bound counts persistent states, not temporary or readout storage.
