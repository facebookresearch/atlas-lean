# Information leakage of a split

For a split $\pi$ into $k$ folds,

$$L(\pi) = \sum_{x < x'} [\pi(x) \ne \pi(x')]\, \mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x'),$$

where the sum runs over the pairs $x < x'$ of elements in the order of `Fin n`, so over each
unordered pair of distinct elements once with the similarity read at $(x, x')$, and $[\cdot]$ is
the Iverson bracket.

## Sources

- R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information leakage with DataSAIL", Nature Communications 16 (2025), 3337, Eq. (2).
