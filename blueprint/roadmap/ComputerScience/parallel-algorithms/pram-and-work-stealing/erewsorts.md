# EREWSorts

An EREW sorter for this fixed `p` sorts all arrays of `p` natural-number keys in
at most `Tsort` rounds. Its `r * p` private registers and `space` scratch cells together
use at most `Ssort` words, in addition to the first `p` input/output cells. Every read
and write stays within these cells. A permutation preserves key multiplicities.
