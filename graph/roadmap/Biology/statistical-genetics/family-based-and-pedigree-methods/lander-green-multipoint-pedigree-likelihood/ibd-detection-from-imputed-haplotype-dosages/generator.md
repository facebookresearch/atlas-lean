# Five-state IBD rate generator

The matrix on the prerequisite's non-IBD state `none` and
its four phased IBD pairs whose off-diagonal entries are `ibdIn` from `none` into each pair,
`ibdOut` from each pair into `none`, and `ibdSwitch` between distinct pairs, with diagonal
entries `-(4 * ibdIn)` at `none` and `-(ibdOut + 3 * ibdSwitch)` at each pair; rates are in
inverse Morgans.
