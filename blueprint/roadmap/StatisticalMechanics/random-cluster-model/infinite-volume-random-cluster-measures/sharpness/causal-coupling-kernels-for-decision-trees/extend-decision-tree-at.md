# Extend Decision Tree At

The causal order on `R` that follows the decision tree, branching on the revealed values, in
 which the coordinates newly queried at steps `0, …, t - 1` are resampled independently and those
 queried at step `t` or later are shared. A node whose coordinate is not in `R` is skipped along
 the branch given by `known` (not counted as a step); at a leaf the remaining coordinates of `R`
 are revealed in the order of `Finset.toList`, each resampled independently.
