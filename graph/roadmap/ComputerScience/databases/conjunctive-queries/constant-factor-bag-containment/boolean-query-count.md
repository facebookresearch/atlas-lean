# Homomorphism count of a Boolean conjunctive query

Let $D$ be a finite relational structure; its facts form a set, not a bag. Let $q$ be a conjunction of relational atoms with all variables existentially quantified. Its canonical structure has the variables and constants occurring in $q$ as vertices and the atoms of $q$ as facts. Under bag semantics the value of the Boolean query is

$$
q(D)=|\operatorname{Hom}(q,D)|.
$$

Each map counted here preserves facts and sends each constant in $q$ to its interpretation in $D$. It is satisfying assignments that are counted, not distinct output tuples.

## Depends on

- [Answers of a conjunctive query](../answers-of-a-conjunctive-query.md)
- [Containment, equivalence and homomorphisms of conjunctive queries](../cores-and-minimization/containment-equivalence-and-homomorphisms-of-conjunctive-queries.md)
- [Schema](../schema.md)

## Proof depends on

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §1.1, footnote 3, and §2.1.
