# The Pinsker algebra is a σ-algebra invariant under the map

Let $(X, \mathcal{B}, \mu)$ be a probability space, $\phi : X \to X$ a measurable map that preserves $\mu$, and $\Pi(\phi)$ its [Pinsker algebra](pinsker-algebra.md). Then $\Pi(\phi)$ is a [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md) on $X$ contained in $\mathcal{B}$, and it is invariant under $\phi$: $\phi^{-1}(B) \in \Pi(\phi)$ for every $B \in \Pi(\phi)$.

## Remarks

Paulin asks: "Montrer que $\Pi(\phi)$ est une $\sigma$-algèbre $\phi$-invariante." (E.39, p. 140), and the invariance step of the solution ends: "Donc $h_\mu(\phi, \phi^{-1}\alpha) = 0$ et $\phi^{-1}(A) \in \Pi(\phi)$." (p. 143). Hochman states: "Proposition 11.4.2. $\Pi$ is a $\sigma$-algebra." (p. 100).

## Depends on

- [Pinsker algebra of a measure-preserving map](pinsker-algebra.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)

## Proof depends on

- [The Pinsker algebra contains the whole space and is closed under complements](pinsker-algebra-contains-the-space-and-complements.md)
- [The Pinsker algebra is closed under finite unions](pinsker-algebra-closed-under-finite-unions.md)
- [The Pinsker algebra is closed under increasing countable unions](pinsker-algebra-closed-under-increasing-unions.md)
- [The Pinsker algebra is closed under preimages by the map](pinsker-algebra-closed-under-preimages.md)
- [Monotone class theorem](../../../../MeasureTheory/not-yet-classified/monotone-class-theorem/generate-monotone-class-eq.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=140), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: exercise E.39, first assertion, p. 140, with its solution, first four paragraphs, pp. 142–143.
- M. Hochman, [*Notes on ergodic theory*](https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf#page=101), course notes dated July 5, 2017: Proposition 11.4.2 and its proof, p. 100.
- Université Paris-Saclay, M2 AAG and MdA 2024–2025, [*TD 4 : Entropie. Sous-décalages*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), exercise 2 (1), p. 1 (statement only).
