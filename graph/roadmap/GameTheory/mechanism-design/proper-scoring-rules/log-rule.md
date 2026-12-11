# Log Rule

X7: the logarithmic rule with scores in `EReal`,
`logRule X q i = ENNReal.log (ENNReal.ofReal (q i))`: it is `Real.log (q i)` when `0 < q i` and
`⊥` when `q i ≤ 0`, in particular `⊥` at probability zero.
