# Run Population

Runs one population from the state `s` with substitution rate `μ`, for coalescent-unit
length `t` (until one lineage is left for the root population): the lineages of `s` merge
in the sampled random-joining order, for each merger that happens within the population;
the clades formed are added to the clusters; and the internal length grows by `μ` times
the time spent by each lineage that carries exactly two of the four taxa. Each two-taxon
lineage contributes an internal edge; suppressing a balanced root adds the lengths of both
such lineages.
