# Subadditivity of the conditional entropy of partitions

Let $(X, \mathcal{B}, \mu)$ be a probability space and $\alpha$, $\beta$, $\gamma$ finite measurable partitions of $X$, with join $\alpha \vee \beta = \{A \cap B : A \in \alpha,\ B \in \beta,\ A \cap B \ne \emptyset\}$. Then the [conditional entropies](conditional-entropy-of-partitions.md) satisfy

$$H_\mu(\alpha \vee \beta \mid \gamma) \le H_\mu(\alpha \mid \gamma) + H_\mu(\beta \mid \gamma),$$

and in particular, for the [entropies](../../../kolmogorov-sinai-entropy/partition-entropy.md), $H_\mu(\alpha \vee \beta) \le H_\mu(\alpha) + H_\mu(\beta)$. More generally, for finite measurable partitions $\alpha_1, \dots, \alpha_n$ of $X$,

$$H_\mu(\alpha_1 \vee \dots \vee \alpha_n) \le \sum_{i=1}^n H_\mu(\alpha_i).$$

## Remarks

The source's claims beyond the statement above. In the particular case $H_\mu(\alpha \vee \beta) \le H_\mu(\alpha) + H_\mu(\beta)$ of two partitions, the source adds that equality holds exactly when $\alpha \perp_\mu \beta$ (Paulin, Proposition 5.1 (5), p. 123). By its definition on p. 119, $\alpha \perp_\mu \beta$ means that $\alpha$ and $\beta$ are independent for $\mu$: $\mu(A \cap B) = \mu(A)\, \mu(B)$ for every $A \in \alpha$ and every $B \in \beta$.

## Depends on

- [Conditional entropy of a finite partition given another](conditional-entropy-of-partitions.md)
- [Entropy of a finite partition](../../../kolmogorov-sinai-entropy/partition-entropy.md)

## Proof depends on

- [Chain rule for the conditional entropy of partitions](chain-rule-for-conditional-entropy.md)
- [Conditioning on a finer partition does not increase entropy](conditioning-on-a-finer-partition.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=123), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: Proposition 5.1 (5), p. 123, with its proof on p. 125.
