# The Pinsker factor has zero entropy

Let $(X, \mathcal{B}, \mu)$ be a probability space, $\phi : X \to X$ a measurable map that preserves $\mu$, and $\Pi(\phi)$ its [Pinsker algebra](pinsker-algebra.md). Then the factor $(X, \Pi(\phi), \mu|_{\Pi(\phi)}, \phi)$ of [The Pinsker algebra defines a factor through the identity map](pinsker-factor-is-a-factor.md) has entropy $0$. For every finite measurable partition $\alpha$ of $(X, \Pi(\phi))$, that is, every finite partition of $X$ into nonempty sets of $\Pi(\phi)$, the [entropy of $\phi$ relative to $\alpha$](../../kolmogorov-sinai-entropy/entropy-rel.md) is $h_\mu(\phi, \alpha) = 0$; hence the supremum of these relative entropies, which is the measure entropy of the factor in the source's definition (Paulin, pp. 127–128), is

$$h_{\mu|_{\Pi(\phi)}}(\phi) = 0.$$

## Depends on

- [Pinsker algebra of a measure-preserving map](pinsker-algebra.md)
- [The Pinsker algebra defines a factor through the identity map](pinsker-factor-is-a-factor.md)
- [Kolmogorov–Sinai entropy](../../kolmogorov-sinai-entropy/ks-entropy.md)
- [Entropy of a transformation relative to a partition](../../kolmogorov-sinai-entropy/entropy-rel.md)

## Proof depends on

- [Subadditivity of the entropy relative to a partition](entropy-of-finite-partitions/subadditivity-of-the-entropy-relative-to-a-partition.md): a partition $\{A_1, \dots, A_n\}$ is the join of the partitions $\{A_i, {}^cA_i\}$.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=143), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: solution of exercise E.39, sixth paragraph, p. 143; exercise E.39, p. 140; the measure entropy as a supremum over measurable partitions, pp. 127–128.
- Université Paris-Saclay, M2 AAG and MdA 2024–2025, [*TD 4 : Entropie. Sous-décalages*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), exercise 2 (2), p. 1 (statement only).
