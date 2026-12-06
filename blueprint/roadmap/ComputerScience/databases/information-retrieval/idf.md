# Idf

Inverse document frequency `idf(t) = log (N / df(t))`, natural logarithm. Needs
`[DecidableEq α]`. Lean's total division and `Real.log 0 = 0` make this `0` when `df(t) = 0`
(a term in no document), so such a term gets weight `0`.
