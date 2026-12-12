# History

The member of the family indexed by `J` binary choices: epoch `j` has size `recentSize j`
for `j < I` and `height + jumpsThrough bits (j - I) * delta` for `j ≥ I`. The inherited
`PiecewiseHistory.sizeFn` uses left-closed intervals, with no finite end for the last.
