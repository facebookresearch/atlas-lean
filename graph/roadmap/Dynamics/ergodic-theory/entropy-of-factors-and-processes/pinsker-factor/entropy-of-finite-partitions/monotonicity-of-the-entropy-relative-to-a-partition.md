# Refining a partition does not decrease the entropy relative to it

Let $(X, \mathcal{B}, \mu)$ be a probability space and $\phi : X \to X$ a measurable map that preserves $\mu$. Let $\alpha$ and $\beta$ be finite measurable partitions of $X$ with $\alpha \preceq \beta$, that is, every set of $\alpha$ is a union of sets of $\beta$. Then the [entropies of $\phi$ relative to these partitions](../../../kolmogorov-sinai-entropy/entropy-rel.md) satisfy

$$h_\mu(\phi, \alpha) \le h_\mu(\phi, \beta).$$

## Depends on

- [Entropy of a transformation relative to a partition](../../../kolmogorov-sinai-entropy/entropy-rel.md)

## Proof depends on

- [Refining a partition does not decrease its conditional entropy](conditional-entropy-of-a-coarser-partition.md)
- [The entropy relative to a partition is a limit and an infimum](existence-of-the-entropy-relative-to-a-partition.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=128), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: Proposition 5.3 (3), p. 128, with its proof on p. 129, which uses formulas (57) and (58), pp. 120–121.
