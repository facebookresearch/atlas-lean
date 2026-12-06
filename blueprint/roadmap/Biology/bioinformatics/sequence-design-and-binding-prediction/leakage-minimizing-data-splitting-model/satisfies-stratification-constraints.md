# Stratification constraints

A split $\pi$ into $k$ folds satisfies the stratification
constraints for $R$ entity types, $C$ classes, split fractions $s_0, \dots, s_{k-1}$ and a
tolerance $\delta$ when

$$\sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r,\ c \in \sigma(x)} \kappa(x) \ge
(1 - \delta)\, s_i\, n_r^c$$

for every fold $i$, every entity type $r < R$ and every class $c < C$.

## Sources

- R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eq. (4).
