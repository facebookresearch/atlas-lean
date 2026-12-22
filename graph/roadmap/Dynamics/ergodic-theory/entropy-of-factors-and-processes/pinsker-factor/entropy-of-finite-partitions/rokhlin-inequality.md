# Rokhlin's inequality for the entropy relative to a partition

Let $(X, \mathcal{B}, \mu)$ be a probability space and $\phi : X \to X$ a measurable map that preserves $\mu$. For finite measurable partitions $\alpha$ and $\beta$ of $X$, the [entropies of $\phi$ relative to these partitions](../../../kolmogorov-sinai-entropy/entropy-rel.md) and the [conditional entropy](conditional-entropy-of-partitions.md) of $\alpha$ given $\beta$ satisfy

$$h_\mu(\phi, \alpha) - h_\mu(\phi, \beta) \le H_\mu(\alpha \mid \beta).$$

## Depends on

- [Entropy of a transformation relative to a partition](../../../kolmogorov-sinai-entropy/entropy-rel.md)
- [Conditional entropy of a finite partition given another](conditional-entropy-of-partitions.md)

## Proof depends on

- [Two entropies differ by at most the conditional entropy](entropy-difference-bound.md)
- [Subadditivity of the conditional entropy of partitions](subadditivity-of-conditional-entropy.md)
- [Conditioning on a finer partition does not increase entropy](conditioning-on-a-finer-partition.md)
- [Conditional entropy of pulled-back partitions](naturality-of-conditional-entropy.md), for $\psi = \phi^i$, which preserves $\mu$.
- [The entropy relative to a partition is a limit and an infimum](existence-of-the-entropy-relative-to-a-partition.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=128), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: Proposition 5.3 (4), "Inégalité de Rokhlin", p. 128, with its proof on p. 129.
