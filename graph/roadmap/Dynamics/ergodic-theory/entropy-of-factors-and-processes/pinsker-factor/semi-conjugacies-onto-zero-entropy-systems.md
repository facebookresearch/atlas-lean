# Semi-conjugacies onto zero-entropy systems are measurable for the Pinsker algebra

Let $(X, \mathcal{B}, \mu)$ be a probability space, $\phi : X \to X$ a measurable map that preserves $\mu$, and $\Pi(\phi)$ its [Pinsker algebra](pinsker-algebra.md). Let $(X', \mathcal{B}', \mu')$ be a probability space and $\phi' : X' \to X'$ a measurable map that preserves $\mu'$, with [Kolmogorov–Sinai entropy](../../kolmogorov-sinai-entropy/ks-entropy.md) $h_{\mu'}(\phi') = 0$. Let $\theta$ be a measured semi-conjugacy from $(X, \mathcal{B}, \mu, \phi)$ to $(X', \mathcal{B}', \mu', \phi')$: there are sets $X_0 \in \mathcal{B}$ and $X'_0 \in \mathcal{B}'$ of full measure with $\phi^{-1}(X_0) = X_0$ and $(\phi')^{-1}(X'_0) = X'_0$, and $\theta : X_0 \to X'_0$ is measurable, satisfies $\mu(\theta^{-1}(B')) = \mu'(B')$ for every $B' \in \mathcal{B}'$, and $\theta(\phi(x)) = \phi'(\theta(x))$ for every $x \in X_0$. Then $\theta$ is $\Pi(\phi)$-measurable:

$$\theta^{-1}(B') \in \Pi(\phi) \quad \text{for every } B' \in \mathcal{B}'.$$

Together with [The Pinsker factor has zero entropy](pinsker-factor-has-zero-entropy.md), this makes the Pinsker factor a maximal factor of zero entropy in the source's sense.

## Remarks

The source asks to show that the Pinsker factor "est un facteur d’entropie nulle de $(X, \mathcal{B}, \mu, \phi)$ qui est maximal (au sens que toute semi-conjugaison mesurée de $(X, \mathcal{B}, \mu, \phi)$ à valeurs dans un système dynamique probabilisé à temps discret d’entropie nulle est $\Pi(\phi)$-mesurable)" (Paulin, E.39, p. 140). For semi-conjugacies of measured systems it states: "nous demandons que la semi-conjugaison soit seulement définie sur des ensembles invariants (voir la partie 0.2 pour une définition) de mesure totale, et on ne demande pas la condition de surjectivité de la semi-conjugaison" (footnote 4, p. 11).

## Depends on

- [Pinsker algebra of a measure-preserving map](pinsker-algebra.md)
- [Kolmogorov–Sinai entropy](../../kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [Relative entropy of a pulled-back partition under an a.e. factor map](../../kolmogorov-sinai-entropy/entropy-rel-preimage-of-ae.md), with $T = \phi$, $S = \phi'$ and $\eta = (B', X' \setminus B')$, applied for $B' \ne X'$ to the extension of $\theta$ to $X$ that is constant on $X \setminus X_0$ with its value in $X' \setminus B'$: that extension pulls $\eta$ back to $(\theta^{-1}(B'), X \setminus \theta^{-1}(B'))$, and it commutes with the maps on $X_0$, a set of full measure. For $B' = X'$, $\theta^{-1}(X') = X_0$; as $\phi^{-1}(X_0) = X_0$ and $\mu(X \setminus X_0) = 0$, every dynamical refinement of $\{X_0, X \setminus X_0\}$ has entropy $0$.
- [Relative entropy is bounded by the Kolmogorov–Sinai entropy](../../kolmogorov-sinai-entropy/entropy-rel-le-ks-entropy.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=143), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: exercise E.39, last assertion, p. 140, with the last paragraph of its solution, p. 143; semi-conjugacies and factors, p. 11, with footnote 4; invariant sets, p. 15.
- Université Paris-Saclay, M2 AAG and MdA 2024–2025, [*TD 4 : Entropie. Sous-décalages*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), exercise 2 (2), p. 1 (statement only).
