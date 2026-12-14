# The Pinsker algebra defines a factor through the identity map

Let $(X, \mathcal{B}, \mu)$ be a probability space, $\phi : X \to X$ a measurable map that preserves $\mu$, and $\Pi(\phi)$ its [Pinsker algebra](pinsker-algebra.md), with $\mu|_{\Pi(\phi)}$ the restriction of $\mu$ to $\Pi(\phi)$. Then $(X, \Pi(\phi), \mu|_{\Pi(\phi)}, \phi)$ is a probability dynamical system: $\phi$ is measurable from $(X, \Pi(\phi))$ to itself and preserves $\mu|_{\Pi(\phi)}$. The identity map of $X$ is a measured semi-conjugacy from $(X, \mathcal{B}, \mu, \phi)$ to it: it is measurable from $(X, \mathcal{B})$ to $(X, \Pi(\phi))$, it sends $\mu$ to $\mu|_{\Pi(\phi)}$, and it commutes with $\phi$. So $(X, \Pi(\phi), \mu|_{\Pi(\phi)}, \phi)$ is a factor of $(X, \mathcal{B}, \mu, \phi)$, the Pinsker factor of $\phi$.

## Remarks

The source states: "L’application $\mathrm{id} : X \to X$ est mesurable de $(X, \mathcal{B})$ dans $(X, \Pi(\phi))$, car $\Pi(\phi)$ est contenue dans $\mathcal{B}$. Elle envoie la mesure $\mu : \mathcal{B} \to [0, 1]$ sur la restriction $\mu|_{\Pi(\phi)}$ de $\mu$ à $\Pi(\phi)$. C’est donc une semi-conjugaison mesurée du système dynamique probabilisé $(X, \mathcal{B}, \mu, \phi)$ à valeurs dans le système dynamique probabilisé $(X, \Pi(\phi), \mu|_{\Pi(\phi)}, \phi)$, et celui-ci est un facteur de $(X, \mathcal{B}, \mu, \phi)$." (Paulin, solution of E.39, p. 143).

## Depends on

- [Pinsker algebra of a measure-preserving map](pinsker-algebra.md)

## Proof depends on

- [The Pinsker algebra is a σ-algebra invariant under the map](pinsker-algebra-is-an-invariant-sigma-algebra.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=143), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: solution of exercise E.39, fifth paragraph, p. 143; exercise E.39, "Facteur de Pinsker", p. 140; probability dynamical systems, p. 10, and semi-conjugacies and factors, p. 11.
- Université Paris-Saclay, M2 AAG and MdA 2024–2025, [*TD 4 : Entropie. Sous-décalages*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), exercise 2 (2), p. 1 (statement only).
