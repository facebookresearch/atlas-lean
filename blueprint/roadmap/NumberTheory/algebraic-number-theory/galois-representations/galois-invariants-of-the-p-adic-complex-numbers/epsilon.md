# Epsilon

The function `ε(d) = ∑_{i ≥ 1, p ^ i ≤ d} 1 / (p ^ i - p ^ (i - 1))` of the proof of
Fontaine–Ouyang, Proposition 4.3, pp. 89–90, written as a sum over `0 ≤ i < Nat.log p d` of
`1 / (p ^ (i + 1) - p ^ i)`, where `Nat.log p d` is the natural-number floor logarithm (for
`p > 1`, `p ^ (i + 1) ≤ d` if and only if `i < Nat.log p d`); `AxSen.epsilon_eq_sum_filter`
recovers the source's formula.
