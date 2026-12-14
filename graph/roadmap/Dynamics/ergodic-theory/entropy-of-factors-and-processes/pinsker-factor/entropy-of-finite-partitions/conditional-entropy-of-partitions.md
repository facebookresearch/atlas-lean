# Conditional entropy of a finite partition given another

Let $(X, \mathcal{B}, \mu)$ be a probability space. A finite measurable partition of $X$ is a finite family of nonempty, pairwise disjoint sets of $\mathcal{B}$ whose union is $X$. Write $\varphi(t) = -t \ln t$ for $t \in [0, 1]$, with $\varphi(0) = 0$. For finite measurable partitions $\alpha$ and $\beta$ of $X$, the conditional entropy of $\alpha$ given $\beta$ is

$$H_\mu(\alpha \mid \beta) = \sum_{A \in \alpha,\ B \in \beta} \varphi\Big(\frac{\mu(A \cap B)}{\mu(B)}\Big)\, \mu(B),$$

where a term with $\mu(B) = 0$ is read as $0$. It is a nonnegative real number. For the trivial partition $\beta = \{X\}$ it is the [entropy](../../../kolmogorov-sinai-entropy/partition-entropy.md) of $\alpha$: $H_\mu(\alpha \mid \{X\}) = H_\mu(\alpha) = \sum_{A \in \alpha} \varphi(\mu(A))$.

## Remarks

The source defines "L’entropie relative d’une partition mesurable $\alpha$ par rapport à une partition mesurable $\beta$" and adds: "On dit aussi l’entropie conditionnelle de $\alpha$ par rapport à $\beta$ ou l’entropie de $\alpha$ conditionnellement à $\beta$" (Paulin, p. 121 and footnote 128).

## Depends on

- [Entropy of a finite partition](../../../kolmogorov-sinai-entropy/partition-entropy.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=121), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: §5.1, measurable partitions, p. 117; the function $\varphi$, the entropy of a partition (59) and the relative entropy, with footnote 128, p. 121; its values and the case $\beta = \{X\}$, p. 122.
