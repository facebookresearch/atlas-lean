# Optimal splits of a graph's dataset are its minimum $k$-sections

**Optimal splits of a graph's dataset are its minimum $k$-sections** (Step 3 of the proof of
Theorem 1). Let $G$ be a simple graph on `Fin n`, let $k \ge 1$, let $q$ satisfy $n = k q$ and
let $C$ be a number of classes. For the dataset of $G$ with one entity type, $C$ classes, split
fractions $s_i = 1/k$ and tolerances $\epsilon = 0$ and $\delta = 1$, a split $\pi$ of the
vertices into $k$ folds is optimal if and only if every fold of $\pi$ has exactly $q$ vertices
and the cut size of $\pi$ is at most that of every split into $k$ folds of exactly $q$ vertices
each.

## Sources

- R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, Methods, section "Proof of Theorem 1", Step 3.
