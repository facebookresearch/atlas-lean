# Cross Trait Penalty

Cross-trait penalty `lam2 / 2 * (∑ k < k', ∑ j, a j k k' * (β k j - β k' j) ^ 2 + ∑ k, ∑
m, ∑ j, b k m j * (β k j - s m j) ^ 2)`, where `a = d.individualWeight`, `b =
d.summaryWeight` and `s = d.summary`. Each unordered distinct individual-trait pair occurs
once (`k < k'`); summary effects are fixed and may be absent (`M = 0`).
