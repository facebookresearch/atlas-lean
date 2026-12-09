# Nowhere equivalence of σ-algebras

Let $(\Omega, \mathcal F, P)$ be an atomless probability space whose measure $P$ is complete and countably additive, and let $\mathcal G \subseteq \mathcal F$ be a sub-$\sigma$-algebra. For $D \in \mathcal F$ write $\mathcal G^D = \{D \cap D' : D' \in \mathcal G\}$.

The $\sigma$-algebra $\mathcal F$ is *nowhere equivalent* to $\mathcal G$ if for every $D \in \mathcal F$ with $P(D) > 0$ there is a set $D_0 \in \mathcal F$ with $D_0 \subseteq D$ such that $P(D_0 \,\triangle\, D_1) > 0$ for every $D_1 \in \mathcal G^D$, where $\triangle$ is the symmetric difference.

Thus no $D_1 \in \mathcal G^D$ agrees with the chosen $D_0$ up to a $P$-null set.

## Sources

- W. He, X. Sun and Y. Sun, "Modeling infinitely many agents", *Theoretical Economics* 12:771–815, 2017, <https://doi.org/10.3982/TE1647>: Section 3.1 (Definition 1) and Section 3.2 ("Large economies": the large economy, Walrasian allocations, the closed graph property and Theorem 1, with Remark 1).
