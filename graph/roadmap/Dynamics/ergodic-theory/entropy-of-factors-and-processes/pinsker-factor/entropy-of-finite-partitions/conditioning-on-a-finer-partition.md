# Conditioning on a finer partition does not increase entropy

Let $(X, \mathcal{B}, \mu)$ be a probability space and $\alpha$, $\beta$, $\gamma$ finite measurable partitions of $X$, and write $\gamma \preceq \beta$ when every set of $\gamma$ is a union of sets of $\beta$. If $\gamma \preceq \beta$, then the [conditional entropies](conditional-entropy-of-partitions.md) satisfy

$$H_\mu(\alpha \mid \beta) \le H_\mu(\alpha \mid \gamma),$$

and in particular, for the [entropy](../../../kolmogorov-sinai-entropy/partition-entropy.md) of $\alpha$, $H_\mu(\alpha \mid \beta) \le H_\mu(\alpha)$.

## Remarks

The source's claims beyond the statement above. In the particular case: "avec égalité si et seulement si $\alpha \perp_\mu \beta$" (Paulin, Proposition 5.1 (4) (ii), p. 123), with the definition: "Deux partitions mesurables $\alpha$ et $\beta$ de $(X, \mathcal{B})$ sont dites indépendantes pour $\mu$, et nous noterons $\alpha \perp_\mu \beta$ (ou $\alpha \perp \beta$ si $\mu$ est sous-entendue), si pour tous les $A \in \alpha$ et $B \in \beta$, nous avons $\mu(A \cap B) = \mu(A)\, \mu(B)$." (p. 119).

## Depends on

- [Conditional entropy of a finite partition given another](conditional-entropy-of-partitions.md)
- [Entropy of a finite partition](../../../kolmogorov-sinai-entropy/partition-entropy.md)

## Proof depends on

- [The function $t \mapsto -t \log t$ is concave on the nonnegative reals](concavity-of-neg-mul-log.md)
- [Finite Jensen inequality for concave functions](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=122), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: Proposition 5.1 (4) (ii), pp. 122–123, with its proof on pp. 124–125, inequality (61) and footnote 133.
