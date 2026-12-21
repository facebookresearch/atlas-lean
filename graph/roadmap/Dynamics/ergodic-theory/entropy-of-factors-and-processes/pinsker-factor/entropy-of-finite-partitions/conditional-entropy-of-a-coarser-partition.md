# Refining a partition does not decrease its conditional entropy

Let $(X, \mathcal{B}, \mu)$ be a probability space and $\alpha$, $\beta$, $\gamma$ finite measurable partitions of $X$. Write $\alpha \preceq \beta$, read "$\alpha$ is coarser than $\beta$", when every set of $\alpha$ is a union of sets of $\beta$. If $\alpha \preceq \beta$, then the [conditional entropies](conditional-entropy-of-partitions.md) satisfy

$$H_\mu(\alpha \mid \gamma) \le H_\mu(\beta \mid \gamma),$$

and in particular, for the [entropies](../../../kolmogorov-sinai-entropy/partition-entropy.md), $H_\mu(\alpha) \le H_\mu(\beta)$.

## Remarks

The source's claims beyond the statement above. In the particular case $H_\mu(\alpha) \le H_\mu(\beta)$, the source adds that equality holds exactly when $\alpha = \beta \ \mathrm{mod}_\mu\ 0$ (Paulin, Proposition 5.1 (4) (i), p. 122). By its definition on p. 120, $\alpha = \beta \ \mathrm{mod}_\mu\ 0$, equality of $\alpha$ and $\beta$ $\mu$-almost everywhere, means that each set of $\alpha$ of positive measure coincides up to a $\mu$-null set with a set of $\beta$.

## Depends on

- [Conditional entropy of a finite partition given another](conditional-entropy-of-partitions.md)
- [Entropy of a finite partition](../../../kolmogorov-sinai-entropy/partition-entropy.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=122), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: Proposition 5.1 (4) (i), p. 122, with its proof on p. 124; the order $\preceq$ on partitions, p. 119.
