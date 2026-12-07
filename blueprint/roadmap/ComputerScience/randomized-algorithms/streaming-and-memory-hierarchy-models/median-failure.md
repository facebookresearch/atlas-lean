# Median failure

Fix a stream length `n ≤ m`, a relative error `0 < ε ≤ 1`, and `0 < δ`. Use
`k = ⌈4 / ε²⌉₊` counters per block and `s = ⌈(32/9) ln(1/δ)⌉₊` blocks, where `⌈·⌉₊` rounds
up to a nonnegative integer. Each register saturates at `h = 1 + ⌈log₂ k⌉ + ⌈log₂ (m + 1)⌉`.
Under the product law of `s` independent blocks, each with `k` independent registers of law
`boundedLaw h n`, the probability that the median of the block means of `2 ^ x - 1` lies
outside the closed interval `[(1 - ε)n, (1 + ε)n]` is at most `δ`.
