# Rc

The control reproduction number at adoption fraction `p` and protection failure probability
`q`, given by the source's next-generation formula (12). The model has `p, q ∈ [0, 1]` and a
nonnegative effective non-competent alternative-host ratio `l`, with positive rates and mosquito
ratio as in `R0`. This formula uses Lean's convention `x / 0 = 0`. It has no model meaning at
`p = 1, q = 0, l = 0`, where the denominator vanishes because no hosts are available.
