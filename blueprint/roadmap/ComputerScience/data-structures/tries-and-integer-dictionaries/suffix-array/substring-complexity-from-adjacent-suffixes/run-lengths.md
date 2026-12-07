# Run Lengths

For `k > 0`, list the edge counts of maximal runs whose LCPs are at least `k`, in order.
`r` counts qualifying edges carried in from a preceding chunk; start at zero for a complete array.
At `k = 0` no new edge qualifies: only a nonzero carry is emitted.
