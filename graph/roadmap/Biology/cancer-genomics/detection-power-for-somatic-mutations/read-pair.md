# Read Pair

The data of one read pair at the locus: the probability `π ∈ [0, 1]` that it is correctly
mapped (from its mapping quality, Eq. 9), the sampling probability `τ ∈ [0, 1]` that a fragment from
a variant-carrying genome copy is aligned there (Eq. 10), the nonnegative likelihoods `p`, `a`, `o`
of its read data under the variant haplotype, the reference haplotype and another locus
(Eqs. 11–13, computed once by a pair hidden Markov model), and its observed strand `S`.
