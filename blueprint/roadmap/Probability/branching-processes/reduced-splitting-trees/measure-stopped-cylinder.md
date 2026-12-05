# Measure stopped Cylinder

For i.i.d. real depths with probability law `ν` and measurable sets `Bᵢ`, the probability
of exactly `k` retained depths in those sets, in plane order, is
`(∏_{i<k} ν(Bᵢ ∩ (−∞,T])) · ν((T,∞))`. Equality with `T` is retained; stopping requires
a strict exceedance. For `k = 0` only the tail factor remains. For comparison,
`MathlibExt.Probability.GaltonWatson.cppTreeProb` assigns a point mass to an integer-depth
list with an explicit root entry; it is not this real-valued cylinder probability.

## Sources

- A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1, pp. 4–5, coalescent point processes (stopping rule, inverse tail and tip-count law).
