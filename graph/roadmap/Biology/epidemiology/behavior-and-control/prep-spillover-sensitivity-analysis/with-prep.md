# Changing one PrEP fraction

For parameters `P`, a group `k` and a number `e`, the
parameters `P` with the PrEP fraction of group `k` replaced by `e`: the fraction of group `j` is
`P.prep j + (if j = k then 1 else 0) * (e - P.prep k)`.
