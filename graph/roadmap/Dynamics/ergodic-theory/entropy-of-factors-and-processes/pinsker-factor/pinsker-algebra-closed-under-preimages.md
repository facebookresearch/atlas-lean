# The Pinsker algebra is closed under preimages by the map

Let $(X, \mathcal{B}, \mu)$ be a probability space, $\phi : X \to X$ a measurable map that preserves $\mu$, and $\Pi(\phi)$ its [Pinsker algebra](pinsker-algebra.md). If $B \in \Pi(\phi)$, then $\phi^{-1}(B) \in \Pi(\phi)$.

## Remarks

Hochman states, after Definition 11.4.1: "Clearly $\Pi$ is $T$-invariant." (p. 99).

## Depends on

- [Pinsker algebra of a measure-preserving map](pinsker-algebra.md)

## Proof depends on

- [Refining a partition does not decrease its conditional entropy](entropy-of-finite-partitions/conditional-entropy-of-a-coarser-partition.md), in its particular case $H_\mu(\alpha) \le H_\mu(\beta)$ for $\alpha \preceq \beta$.
- [Dynamical refinement commutes with pullback along a factor map](../../kolmogorov-sinai-entropy/iterate-join-preimage.md), for $\pi = T = S = \phi$.
- [The entropy relative to a partition is a limit and an infimum](entropy-of-finite-partitions/existence-of-the-entropy-relative-to-a-partition.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=142), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: solution of exercise E.39, fourth paragraph, pp. 142–143.
- M. Hochman, [*Notes on ergodic theory*](https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf#page=100), course notes dated July 5, 2017: §11.4, p. 99 (stated without proof).
