# The leakage of a split of a graph's dataset is its cut size

**The leakage of a split of a graph's dataset is its cut size** (Step 3 of the proof of
Theorem 1). For a simple graph $G$ on `Fin n` and every split $\pi$ of its vertices into $k$
folds, the leakage of $\pi$ on the dataset of $G$ (`graphDataset`) is the number of edges whose
ends lie in different folds, $L(\pi) = \sum_{uv \in E} [\pi(u) \ne \pi(v)]$ (`cutSize`).

## Sources

- R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, Methods, section "Proof of Theorem 1", Step 3.
