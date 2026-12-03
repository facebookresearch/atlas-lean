# Entropy under powers, independent products and mixtures

Sampling a single trajectory every $k$ steps changes the unit of time. Running two independent trajectories in parallel keeps the clock but adds a second observation at each step. Neither operation is the same as drawing one invariant law at the outset and using it for the entire run.

## Expansion

- For a probability-preserving $T$ and integer $k\ge1$, prove $h(T^k)=k h(T)$. Under $T^k$ the partition recording the first $k$ symbols of a $P$-name reads consecutive blocks of length $k$; the single-symbol partition reads a coarsening. Take suprema to get both bounds. For an automorphism, backward blocks have the same entropy as forward blocks by translation of the time interval, giving $h(T^{-k})=k h(T)$. The zeroth power is the identity even when $h(T)=\infty$.
- For two probability systems on their product σ-algebra with the product law, prove $h(T\times S)=h(T)+h(S)$. On a rectangular partition the two block laws are independent at each block length; independence of successive times within either coordinate is not required. For the upper bound approximate arbitrary finite observations by coarsenings of rectangular partitions, using the algebra of finite unions of rectangles.
- For invariant probabilities $\mu,\nu$ on the same system and $0<t<1$, prove $h_{t\mu+(1-t)\nu}(T)=t h_\mu(T)+(1-t)h_\nu(T)$. Revealing the single choice of law changes an entire block's entropy by at most the binary entropy of $t$. Divide by block length and take limits, then join two test partitions to approximate both suprema at once. The argument allows infinite system entropy.

## Depends on

- [KS entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Independent product and mixture tests on finite labels](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

- [Observation distance and exhaustion](information-in-orbit-names.md)
- [Finite joint-law chain rule](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)
- [Zero entropy of the identity](../kolmogorov-sinai-entropy/ks-entropy-id.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, Proposition 5.3(6–7), pp. 128–131, and E.35–36 with solutions, pp. 139, 141–142.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §§9.4–9.6, Propositions 9.15 and 9.18 and E.9.44–45, pp. 90–94.
- Université Paris-Saclay, [M2 ergodic theory, TD 4](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), 2024–25, exercise 1, p. 1.
