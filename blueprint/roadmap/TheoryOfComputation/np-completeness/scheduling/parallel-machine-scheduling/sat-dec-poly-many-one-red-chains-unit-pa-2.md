# SAT reduces to PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|Σw_iC_i`

The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per the Brucker–Knust classification (*Complexity results for
scheduling problems*, class "Parallel batching problems", minimal NP-hard),
$1|\mathrm{chains}; p_i = 1; \text{p-batch}; b \lt n|\sum w_i C_i$ is NP-hard in the strong sense
(reason given: "Parallel machine problem"; the same classification, class "Parallel machine problems
without preemption", lists $P2|p_i = 1; \mathrm{chains}|\sum w_i C_i$ as NP-hard in the strong
sense, citing Timkovsky (2003)).
