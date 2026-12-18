# Chain rule for the conditional entropy of partitions

Let $(X, \mathcal{B}, \mu)$ be a probability space and $\alpha$, $\beta$, $\gamma$ finite measurable partitions of $X$. Write $\alpha \vee \beta = \{A \cap B : A \in \alpha,\ B \in \beta,\ A \cap B \ne \emptyset\}$ for their join. Then the [conditional entropies](conditional-entropy-of-partitions.md) satisfy

$$H_\mu(\alpha \vee \beta \mid \gamma) = H_\mu(\alpha \mid \beta \vee \gamma) + H_\mu(\beta \mid \gamma).$$

In particular, for the [entropies](../../../kolmogorov-sinai-entropy/partition-entropy.md), $H_\mu(\alpha \vee \beta) = H_\mu(\alpha \mid \beta) + H_\mu(\beta)$.

## Depends on

- [Conditional entropy of a finite partition given another](conditional-entropy-of-partitions.md)
- [Entropy of a finite partition](../../../kolmogorov-sinai-entropy/partition-entropy.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=122), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: Proposition 5.1 (3), p. 122, with its proof on p. 124; joins of partitions, p. 118.
