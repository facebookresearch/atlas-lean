# Exit condition

`HasExitEdges W t` says: for every node `v` with `IsNodeOf W v` and
`scc W v ≠ {t}`, some `e ∈ W` has `e.1 ∈ scc W v` and `e.2 ∉ scc W v`.

## Sources

- Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Lemma 1, condition 2.
