# A fork has one outgoing arc per read of the second amplicon

The number of arcs out of
`fork i w _` is the number `q` of reads of `A (i + 1)` in `block A m i w`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Figure 1 (the edges `(v_fork, v)` for `v ∈ C ∩ A_{i+1}`).
