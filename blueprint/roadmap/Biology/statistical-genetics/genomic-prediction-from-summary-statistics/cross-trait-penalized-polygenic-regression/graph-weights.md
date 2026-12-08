# Graph Weights

The symmetric weight matrix at SNP `j` on the `K` individual-level and `M` summary traits:
the entry between distinct individual-level traits `k < k'` (in either order) is
`d.individualWeight j k k'`, the entry between individual-level trait `k` and summary
trait `m` (in either order) is `d.summaryWeight k m j`, and the diagonal and
summary-to-summary entries are zero.
