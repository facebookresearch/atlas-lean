# Size constraints

A split $\pi$ into $k$ folds satisfies the size constraints for $R$
entity types, split fractions $s_0, \dots, s_{k-1}$ and a tolerance $\epsilon$ when

$$\sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r} \kappa(x) \ge (1 - \epsilon)\, s_i\, n_r$$

for every fold $i$ and every entity type $r < R$.

## Sources

- R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eq. (3).
