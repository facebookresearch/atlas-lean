# Adaptive composite of the first `k` stages

Stage `n` runs on the `n`th sample block
with the `n`th seed component, in view of the transcript of the earlier stages; the seed law
is the product of the stages' seed laws and the output is the full transcript. The composite
of `k + 1` stages appends stage `k` to the `k`-stage composite by `adaptiveCompPair`.
