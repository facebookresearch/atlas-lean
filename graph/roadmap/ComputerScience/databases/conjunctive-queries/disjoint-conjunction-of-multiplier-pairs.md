# Disjoint conjunction of multiplier pairs

Let $q, q' \in \mathbb{Q}_{>0}$. Let $\Sigma_1$ and $\Sigma_2$ be finite relational schemas that both contain the distinguished constants $\mathfrak{m}$ and $\mathfrak{v}$, have disjoint sets of relation symbols, and share no other constant symbols. Suppose $(\varrho_s, \varrho_b)$ is a pair of Boolean conjunctive queries over $\Sigma_1$ that [multiplies by](multiplier-pair-of-boolean-cqs.md) $q$, and $(\varrho'_s, \varrho'_b)$ is a pair of Boolean conjunctive queries over $\Sigma_2$ that multiplies by $q'$. Then, over the union schema $\Sigma_1 \cup \Sigma_2$, the pair of disjoint conjunctions $(\varrho_s \mathbin{\bar{\wedge}} \varrho'_s, \varrho_b \mathbin{\bar{\wedge}} \varrho'_b)$ multiplies by $q q'$.

## Depends on

- [Multiplier pair of Boolean conjunctive queries](multiplier-pair-of-boolean-cqs.md)

## Proof depends on

- [Homomorphism count of a disjoint conjunction](homomorphism-count-of-disjoint-conjunction.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, "Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability", *Proceedings of the ACM on Management of Data* 2(2) (PODS 2024), Article 103, pp. 1–24, 2024, <https://doi.org/10.1145/3651604> (not read; unverified); read as arXiv:2503.18003v1, <https://arxiv.org/abs/2503.18003v1>, whose numbering and pagination are used: Section 3, Lemma 4 (p. 7).
