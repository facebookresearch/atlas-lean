# Extend Decision Tree Triple

The triple order on `R` that follows the decision tree, branching on the revealed values: for
 the step `some t`, the coordinates newly queried at steps `0, …, t - 1` are in mode `before`, the
 one queried at step `t` in mode `flip` and later ones in mode `after`; for `none`, all queried
 coordinates are in mode `after`. A node whose coordinate is not in `R` is skipped along the branch
 given by `known` (not counted as a step); at a leaf the remaining coordinates of `R` are revealed
 in the order of `Finset.toList`, in mode `before`.
