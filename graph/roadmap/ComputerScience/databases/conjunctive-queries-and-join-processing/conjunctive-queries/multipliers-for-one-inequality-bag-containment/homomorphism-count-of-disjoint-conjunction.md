# Homomorphism count of a disjoint conjunction

Let $\Sigma$ be a finite relational schema with constants, let $D$ be a finite relational structure over $\Sigma$, and let $\rho$ and $\rho'$ be Boolean conjunctive queries over $\Sigma$ (each with or without inequalities) in the setting of [multiplier pairs of Boolean conjunctive queries](multiplier-pair-of-boolean-cqs.md). Then the homomorphism count of their disjoint conjunction $\rho \mathbin{\bar{\wedge}} \rho'$ on $D$ factors as

$$
(\rho \mathbin{\bar{\wedge}} \rho')(D) = \rho(D)\,\rho'(D).
$$

## Depends on

- [Multiplier pair of Boolean conjunctive queries](multiplier-pair-of-boolean-cqs.md)

## Proof depends on

None.

## Sources

- Jerzy Marcinkowski and Mateusz Orda, "Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability", *Proceedings of the ACM on Management of Data* 2(2) (PODS 2024), Article 103, pp. 1–24, 2024, <https://doi.org/10.1145/3651604> (not read; unverified); read as arXiv:2503.18003v1, <https://arxiv.org/abs/2503.18003v1>, whose numbering and pagination are used: Section 2.2, Lemma 1 (p. 6).
