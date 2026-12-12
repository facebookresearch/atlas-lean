# Exact P-values and score thresholds of position weight matrices have no polynomial-time algorithm unless P = NP

**Exact P-values and score thresholds of position weight matrices have no polynomial-time
algorithm unless P = NP**, already for two-letter integer matrices. For every fixed rational
two-letter background `0 < a < d`, the background is normalized and every word has positive
probability; exact score-to-P-value computation admits the two-call polynomial-time reduction
above, so it has no polynomial-time algorithm unless `P = NP`. Under a uniform background, exact
P-value-to-threshold computation, with the highest-accessible-score convention, admits the
polynomial-time rank-search reduction above and likewise has no polynomial-time algorithm unless
`P = NP`.

## Sources

- H. Touzet and J.-S. Varré, "Efficient and accurate P-value computation for Position Weight Matrices", Algorithms for Molecular Biology 2 (2007), 15, section "Complexity of the P-value problem": Theorem 1, the two-letter instances in the proof of Lemma 1, and the subsections "Reduction to the From score to P-value problem" (any background giving every word positive probability) and "Reduction to the From P-value to score problem" (uniform background). The fixed two-letter backgrounds here combine those reductions with Lemma 1's instances. https://doi.org/10.1186/1748-7188-2-15.
