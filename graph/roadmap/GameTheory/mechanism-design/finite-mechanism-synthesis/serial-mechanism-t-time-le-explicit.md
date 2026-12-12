# Construction cost, explicit form

For every instance and declared dimensions `n`, `m`,
with structural size `S = inputBits`, the emission of the mechanism takes at most
`(n + 1) mechStepBound m S + (n + 1)(m + 1 + transferCodeBound S)` ticks: the first term bounds
the row scans, reads, subtractions and writes of the `n + 1` types, the second the final
reversal of the output. No shape hypothesis is needed.
