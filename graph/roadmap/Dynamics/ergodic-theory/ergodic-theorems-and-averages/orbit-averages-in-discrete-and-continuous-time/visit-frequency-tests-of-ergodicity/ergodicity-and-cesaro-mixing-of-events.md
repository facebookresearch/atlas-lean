# Ergodicity as Cesàro mixing of events

Let $(X, \mathcal{B}, \mu)$ be a probability space and $T : X \to X$ a measurable map that preserves $\mu$, that is, $\mu(T^{-1}A) = \mu(A)$ for every $A \in \mathcal{B}$. Call $T$ ergodic if every $A \in \mathcal{B}$ with $T^{-1}A = A$ (an [invariant set](../../birkhoff-ergodic-theorem/is-invariant-set.md)) has $\mu(A) = 0$ or $\mu(A) = 1$. The following are equivalent.

1. $T$ is ergodic.
2. For all $A, B \in \mathcal{B}$,

    $$\lim_{n \to \infty} \frac{1}{n} \sum_{k=0}^{n-1} \mu(T^{-k}A \cap B) = \mu(A)\,\mu(B).$$

3. For every $A \in \mathcal{B}$,

    $$\lim_{n \to \infty} \frac{1}{n} \sum_{k=0}^{n-1} \mu(T^{-k}A \cap A) = \mu(A)^2.$$

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=66), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027: §2.1 (definition of ergodicity), p. 39; exercise E.13, assertions (1), (4) and (5), p. 66; its solution, (5) ⇒ (4) on p. 71 and (4) ⇒ (1) and (1) ⇒ (5) on p. 72.
- K. Dajani and S. Dirksin, [*A Simple Introduction to Ergodic Theory*](https://webspace.science.uu.nl/~kraai101/lecturenotes2009.pdf), lecture notes dated December 18, 2008: Corollary 2.1.1 and its proof, pp. 36–37.
- Université Paris-Saclay, M2 AAG and MdA 2024–2025, [*TD 2: Ergodicity, Birkhoff’s Theorem, Kingman and Oseledets’ Theorems*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD2_TheoErg2024_en.pdf), exercise 1, p. 1 (statement only).
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=35), course notes, École normale supérieure, exercise E.4.20 (1 ⇒ 2), p. 35, with a hint on p. 36.
