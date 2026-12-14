# The entropy relative to a partition is a limit and an infimum

Let $(X, \mathcal{B}, \mu)$ be a probability space and $\phi : X \to X$ a measurable map that preserves $\mu$, that is, $\mu(\phi^{-1}(B)) = \mu(B)$ for every $B \in \mathcal{B}$. Let $\alpha$ be a finite measurable partition of $X$ (a finite family of nonempty, pairwise disjoint sets of $\mathcal{B}$ whose union is $X$), and for $n \ge 1$ let

$$\alpha_n = \alpha \vee \phi^{-1}\alpha \vee \dots \vee \phi^{-(n-1)}\alpha$$

be its [dynamical refinement](../../../kolmogorov-sinai-entropy/iterate-join.md), the partition of $X$ into the nonempty sets $A_0 \cap \phi^{-1}(A_1) \cap \dots \cap \phi^{-(n-1)}(A_{n-1})$ with $A_0, \dots, A_{n-1} \in \alpha$. Then the limit of $\frac{1}{n} H_\mu(\alpha_n)$, where $H_\mu$ is the [entropy of a finite partition](../../../kolmogorov-sinai-entropy/partition-entropy.md), exists, lies in $[0, \infty)$ and is an infimum:

$$\lim_{n \to \infty} \frac{1}{n} H_\mu(\alpha_n) = \inf_{n \ge 1} \frac{1}{n} H_\mu(\alpha_n).$$

This limit is the [entropy of $\phi$ relative to $\alpha$](../../../kolmogorov-sinai-entropy/entropy-rel.md), $h_\mu(\phi, \alpha)$.

## Remarks

The source's claims beyond the statement above. "Si $\phi$ est inversible, alors nous avons aussi $h_\mu(\phi, \alpha) = \lim_{n \to +\infty} \frac{1}{2n+1} H_\mu\big(\bigvee_{i=-n}^{n} \phi^{-i} \alpha\big) = \inf_{n \in \mathbb{N}} \frac{1}{2n+1} H_\mu\big(\bigvee_{i=-n}^{n} \phi^{-i} \alpha\big)$." (Paulin, Proposition 5.3 (1), p. 128).

## Depends on

- [Entropy of a transformation relative to a partition](../../../kolmogorov-sinai-entropy/entropy-rel.md)
- [Dynamical refinement of a partition](../../../kolmogorov-sinai-entropy/iterate-join.md)
- [Entropy of a finite partition](../../../kolmogorov-sinai-entropy/partition-entropy.md)

## Proof depends on

- [Fekete's lemma with a general normalization](../../../../../StatisticalMechanics/random-cluster-model/free-energy-of-the-random-cluster-model/fkl-tendsto-div-of-subadditive.md), with normalization $n$: the sequence $H_\mu(\alpha_n)$ is subadditive.
- [Subadditivity of the conditional entropy of partitions](subadditivity-of-conditional-entropy.md)
- [Conditional entropy of pulled-back partitions](naturality-of-conditional-entropy.md), for $\psi = \phi^m$, which preserves $\mu$.
- [Dynamical refinement commutes with pullback along a factor map](../../../kolmogorov-sinai-entropy/iterate-join-preimage.md), for $\pi = \phi^m$ and $T = S = \phi$.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=128), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: definition (62), p. 127; Proposition 5.3 (1), p. 128, with its proof on p. 129, which applies Fekete's lemma (Lemma 2.7, p. 46).
