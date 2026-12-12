# The folds of a split share out each entity type

For a dataset, a split $\pi$ into $k$
folds and an entity type $r$, the cardinalities of type $r$ in the $k$ folds add up to the total
cardinality of type $r$: $\sum_i \sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r} \kappa(x) = n_r$.

## Sources

- R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eq. (3) and the definition of $n_r$.
