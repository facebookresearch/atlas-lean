# Pinsker algebra of a measure-preserving map

Let $(X, \mathcal{B}, \mu)$ be a probability space and $\phi : X \to X$ a measurable map that preserves $\mu$, that is, $\mu(\phi^{-1}(B)) = \mu(B)$ for every $B \in \mathcal{B}$. The Pinsker algebra of $\phi$ is the set of events

$$\Pi(\phi) = \{B \in \mathcal{B} : h_\mu(\phi, \{B, {}^cB\}) = 0\},$$

those $B \in \mathcal{B}$ for which the [partition of $X$ by $B$ and its complement](partition-by-an-event.md) has [entropy relative to $\phi$](../../kolmogorov-sinai-entropy/entropy-rel.md) equal to $0$.

## Remarks

Paulin defines, for a probability dynamical system $(X, \mathcal{B}, \mu, \phi)$ in discrete time: "posons $\Pi(\phi) = \{B \in \mathcal{B} : h_\mu(\phi, \{B, {}^cB\}) = 0\}$" (E.39, "Facteur de Pinsker", p. 140). Hochman defines: "The Pinsker algebra […] of a m.p.s. $(X, \mathcal{B}, \mu, T)$ is $\Pi = \{A \in \mathcal{F} : h_\mu(T, \mathcal{P}_A) = 0\}$" (Definition 11.4.1, p. 99).

## Depends on

- [Partition of a space by an event and its complement](partition-by-an-event.md)
- [Entropy of a transformation relative to a partition](../../kolmogorov-sinai-entropy/entropy-rel.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=140), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: exercise E.39, p. 140; probability dynamical systems, p. 10.
- M. Hochman, [*Notes on ergodic theory*](https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf#page=100), course notes dated July 5, 2017: Definition 11.4.1, p. 99.
- Université Paris-Saclay, M2 AAG and MdA 2024–2025, [*TD 4 : Entropie. Sous-décalages*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), exercise 2, p. 1 (statement only).
