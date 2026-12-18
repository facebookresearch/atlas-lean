# Conditional entropy of pulled-back partitions

Let $(X, \mathcal{B}, \mu)$ be a probability space, $(X', \mathcal{B}')$ a measurable space and $\psi : X \to X'$ a measurable map, and write $\psi_*\mu$ for the image measure, $\psi_*\mu(B') = \mu(\psi^{-1}(B'))$ for $B' \in \mathcal{B}'$. For a finite measurable partition $\alpha'$ of $X'$ (a finite family of nonempty, pairwise disjoint measurable sets whose union is $X'$), its pullback is the finite measurable partition

$$\psi^{-1}\alpha' = \{\psi^{-1}(A') : A' \in \alpha',\ \psi^{-1}(A') \ne \emptyset\}$$

of $X$. Then for all finite measurable partitions $\alpha'$ and $\beta'$ of $X'$, the [conditional entropies](conditional-entropy-of-partitions.md) agree:

$$H_\mu(\psi^{-1}\alpha' \mid \psi^{-1}\beta') = H_{\psi_*\mu}(\alpha' \mid \beta').$$

In particular the [entropies](../../../kolmogorov-sinai-entropy/partition-entropy.md) agree: $H_\mu(\psi^{-1}\alpha') = H_{\psi_*\mu}(\alpha')$.

## Depends on

- [Conditional entropy of a finite partition given another](conditional-entropy-of-partitions.md)
- [Entropy of a finite partition](../../../kolmogorov-sinai-entropy/partition-entropy.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=122), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: Proposition 5.1 (2), p. 122, with its proof on p. 123; pullback partitions, p. 120.
