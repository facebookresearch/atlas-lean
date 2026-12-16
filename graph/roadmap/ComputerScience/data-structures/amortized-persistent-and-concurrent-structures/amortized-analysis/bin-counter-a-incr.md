# Bin Counter a incr

For every Boolean list `bs`,
`(binCounterTIncr bs : ℝ) + binCounterPhi (binCounterIncr bs) -
binCounterPhi bs = 2`, where the potential is the number of `true`
bits. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `a_incr`.)
