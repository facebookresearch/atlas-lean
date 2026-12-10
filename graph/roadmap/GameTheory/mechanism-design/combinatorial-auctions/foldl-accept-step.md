# Foldl accept Step

Suppose the remaining list `L` is in nonincreasing key order, the accepted bids `acc` belong
to the prefix `P` and have pairwise disjoint bundles, and every key in `acc` is at least every
key in `L`. Scanning `L` preserves pairwise disjointness and retains every bid in `acc`. For each
`j` in `L`, either `j` is retained or some final winner `w` intersects its bundle, has key at
least that of `j`, and precedes `j` in `P ++ L`.
