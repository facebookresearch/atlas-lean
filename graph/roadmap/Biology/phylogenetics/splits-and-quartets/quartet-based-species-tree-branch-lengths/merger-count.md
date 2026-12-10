# Merger Count

Number of mergers among the `m` lineages of one population. For a population of finite
coalescent-unit length `t`, it counts the `i < m - 1` whose elapsed time after `i + 1`
mergers is at most `t`; for the root population, which runs until one lineage is left, it
is `m - 1`.
