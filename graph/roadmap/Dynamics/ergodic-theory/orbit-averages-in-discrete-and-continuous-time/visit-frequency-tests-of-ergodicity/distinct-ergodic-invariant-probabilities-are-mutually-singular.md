# Distinct ergodic invariant probabilities are mutually singular

Let $(X, \mathcal{B})$ be a measurable space, $T : X \to X$ a measurable map, and $\mu$ and $\nu$ probability measures on $(X, \mathcal{B})$ that $T$ preserves, that is, $\mu(T^{-1}A) = \mu(A)$ and $\nu(T^{-1}A) = \nu(A)$ for every $A \in \mathcal{B}$. Suppose that $T$ is ergodic for both: every $A \in \mathcal{B}$ with $T^{-1}A = A$ (an [invariant set](../../birkhoff-ergodic-theorem/is-invariant-set.md)) has $\mu(A) \in \{0, 1\}$ and $\nu(A) \in \{0, 1\}$. If $\mu \ne \nu$, then $\mu$ and $\nu$ are mutually singular: there is a set $S \in \mathcal{B}$ with $\mu(S) = 1$ and $\nu(S) = 0$.

## Remarks

The source states: "Soit $(X, \mathcal{B}, \varphi)$ un système dynamique mesurable. Soient $\mu$ et $\nu$ deux mesures de probabilité invariantes pour $(X, \mathcal{B}, \varphi)$. […] Montrer que si $\mu$ et $\nu$ sont ergodiques, alors elles sont égales ou étrangères." (Paulin, E.14, p. 67), with the definition "Deux mesures $\mu'$ et $\nu'$ sur un espace mesurable $(X', \mathcal{B}')$ sont étrangères (on dit « mutually singular » en anglais) s’il existe un ensemble mesurable de mesure pleine pour l’une et de mesure nulle pour l’autre." (footnote 83, p. 67). Dajani and Dirksin state: "Theorem 2.1.2 Suppose $\mu_1$ and $\mu_2$ are probability measures on $(X, \mathcal{F})$, and $T : X \to X$ is measurable and measure preserving with respect to $\mu_1$ and $\mu_2$. Then, […] (ii) if $T$ is ergodic with respect to $\mu_1$ and $\mu_2$, then either $\mu_1 = \mu_2$ or $\mu_1$ and $\mu_2$ are singular with respect to each other." (p. 39).

## Depends on

- [Invariant set of a map](../../birkhoff-ergodic-theorem/is-invariant-set.md)
- [Ergodic iff invariants Trivial](../../../not-yet-classified/ergodic-structure/ergodic-iff-invariants-trivial.md)

## Proof depends on

- [Birkhoff pointwise ergodic theorem (ergodic case)](../../birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md): applied, for each of $\mu$ and $\nu$, to the indicator function of a set $A \in \mathcal{B}$ with $\mu(A) \ne \nu(A)$, it gives disjoint measurable sets of full $\mu$-measure and of full $\nu$-measure on which the visit frequencies of $A$ tend to $\mu(A)$ and to $\nu(A)$.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=67), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027: §2.1 (definition of ergodicity), p. 39; exercise E.14, second assertion, and footnote 83, p. 67, with the solution on p. 73.
- K. Dajani and S. Dirksin, [*A Simple Introduction to Ergodic Theory*](https://webspace.science.uu.nl/~kraai101/lecturenotes2009.pdf), lecture notes dated December 18, 2008: Theorem 2.1.2 (ii), p. 39, with its proof on pp. 39–40.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=35), course notes, École normale supérieure, exercise E.4.21, p. 35 (statement only).
- Université Paris-Saclay, M2 AAG and MdA 2024–2025, [*TD 2: Ergodicity, Birkhoff’s Theorem, Kingman and Oseledets’ Theorems*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD2_TheoErg2024_en.pdf), exercise 3 (2), p. 1 (statement only).
