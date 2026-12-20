# Tree profiles: the single-class and atomic scores

Let `T` be a profile of unrooted binary
phylogenetic trees on the taxa `X`, indexed by `ι`, each tree read as its set of splits seen from a
reference taxon `a`. The generalized score of the partition into one class is the number of trees
times the weight of the majority consensus tree of the whole profile. The generalized score of the
partition into singletons is the sum over the trees of their numbers of internal splits, which for
$n \ge 3$ taxa is the number of trees times $n - 3$.

Source's version: the source's trees need not be resolved, so it states the atomic value as
$W^m = \sum_i n_i \le m(n - 3)$; here the trees are binary, and the bound holds with equality.

## Sources

- A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC Bioinformatics 14 (2013), 46, Definition 1 and the text after it.
