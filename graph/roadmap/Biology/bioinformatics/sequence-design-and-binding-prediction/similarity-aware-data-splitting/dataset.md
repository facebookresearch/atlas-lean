# Datasets for leakage-minimizing data splitting

A dataset has $n$ data elements, indexed
by `Fin n`; each element $x$ has an entity type $t(x) \in \mathbb{N}$, a cardinality
$\kappa(x) \in \mathbb{N}$ and a finite set of classes $\sigma(x) \subseteq \mathbb{N}$, and each
ordered pair of elements has a similarity $\mathrm{sim}(x, x') \in \mathbb{R}$. Entity types and
classes are numbered from $0$.

## Sources

- R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, section "The (k, R, C)-DataSAIL problem".
