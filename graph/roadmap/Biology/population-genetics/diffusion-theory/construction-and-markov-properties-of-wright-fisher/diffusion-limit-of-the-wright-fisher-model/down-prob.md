# Down Prob

Probability that one step of the Moran model with immigration and selection takes the
frequency `x` of type 1 to `x - 1 / J`:
`P₋(x) = x (m (1 - p) + (1 - m) (1 - x (1 + s) / (1 + x s)))`. A type-1 individual dies
(probability `x`) and is replaced by a type-2 individual: an immigrant (probability `m`, of type 2
with probability `1 - p`) or the offspring of a resident chosen with weight `1 + s` for type 1 and
`1` for type 2 (probability `1 - m`, of type 2 with probability `1 - x (1 + s) / (1 + x s)`).
Meaningful for `s > -1`, `m, p ∈ [0, 1]` and `x ∈ [0, 1]`; elsewhere it is the formula evaluated
with Lean's total division (`a / 0 = 0`).
