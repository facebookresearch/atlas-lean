# Single-scale bound, covering-number form

For a set of empirical `L2` norm at most
one, the complexity is at most `α` plus the root of twice the log covering number over `n`.
The covering number must not be infinite, since the extended-natural `toNat` function sends
infinity to zero and the claim would otherwise be false. Scale zero is allowed and reduces
to Massart's lemma; at sample size zero the complexity is zero and the root-log term
vanishes by the division-by-zero convention, but the scale term remains, so the bound reads
zero at most the scale.
