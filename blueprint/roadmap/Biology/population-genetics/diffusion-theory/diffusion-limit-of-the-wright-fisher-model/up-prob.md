# Up Prob

Probability that one step of the Moran model with immigration and selection takes the
frequency `x` of type 1 to `x + 1 / J`:
`P₊(x) = (1 - x) (m p + (1 - m) x (1 + s) / (1 + x s))`. A type-2 individual dies (probability
`1 - x`) and is replaced by a type-1 individual: an immigrant (probability `m`, of type 1 with
probability `p`) or the offspring of a resident chosen with weight `1 + s` for type 1 and `1` for
type 2 (probability `1 - m`, of type 1 with probability `x (1 + s) / (1 + x s)`). Meaningful for
`s > -1`, `m, p ∈ [0, 1]` and `x ∈ [0, 1]`; elsewhere it is the formula evaluated with Lean's
total division (`a / 0 = 0`).
