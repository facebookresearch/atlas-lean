# Skorokhod Partition EDist

Skorokhod J1 extended distance between partition-valued paths on `[0, T]`: the infimum
over increasing bijections `φ` of `[0, T]` of
`max (sup_t edist (φ t) t) (sup_t edist (f t) (g (φ t)))`, with the discrete 0-1 distance on
partitions. Same formula as the real J1 distance of
`MathlibExt.Probability.Martingale.FunctionalCLT`, for finite-state paths.
