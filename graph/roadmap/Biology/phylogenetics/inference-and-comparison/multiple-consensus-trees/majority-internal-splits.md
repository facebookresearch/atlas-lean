# Tree profiles: the majority splits of a sub-profile

Let `T` be a profile of unrooted binary
phylogenetic trees on the taxa `X`, indexed by `ι`, each tree read as its set of splits seen from a
reference taxon `a`. The majority splits of a sub-profile are the splits of its trees with at least
two taxa on the side away from `a`, other than the split that separates `a` alone, and with support
more than half the number of its trees.

## Sources

- A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC Bioinformatics 14 (2013), 46, Background, where a bipartition is a majority bipartition when its support exceeds half the size of the profile, and the majority-rule consensus tree consists of the majority bipartitions.
