# Weighted Sum QT

Counted weighted sum of binary rationals, accumulating from the last index with `mulQT` and
`addQT`; the new term is always the first operand of the addition. When every weight and every
value has a positive denominator, the result has a positive denominator and denotes
`∑ i, qval (p i) * qval (w i)` (`weightedSumQT_spec`); with a zero denominator it need not, since
`addQT` need not.
