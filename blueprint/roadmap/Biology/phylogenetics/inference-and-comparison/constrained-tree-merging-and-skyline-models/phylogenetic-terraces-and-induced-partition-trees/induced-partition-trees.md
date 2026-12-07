# Induced partition trees and the edge map of a supermatrix

For finite species `X`
and `k ≥ 2` partition subsets `Y i`, construct `T|Y i` for every unrooted binary species tree
`T` and every partition of at least two taxa by pruning excluded leaves and suppressing
degree-two vertices. Its edge map sends `A|B` to `(A ∩ Y i)|(B ∩ Y i)` when both sides are
nonempty, and to `none` exactly when the restriction is trivial. The nontrivial image is an
edge of the induced tree. Several original edges may map to the same edge after suppression.
`PartialTerrace` compares induced trees on a nonempty selection; `FullTerrace` uses all
partitions, with the same size condition wherever an induced tree is used.

## Sources

- Chernomor, von Haeseler and Minh (2016), Background and Eq. (2), https://doi.org/10.1093/sysbio/syw037; Sanderson, McMahon and Steel (2011), Science 333, 448–450.
