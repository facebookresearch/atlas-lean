# The smaller star query has no more matches on any database

For the pair of polynomial star queries $\pi_s,\pi_b$ and every database $D$, including databases with identified constants,

$$
\pi_s(D)\le\pi_b(D).
$$

## Proof sketch

The source gives a homomorphism from $\pi_b$ onto the variables of $\pi_s$. It fixes the common variables, sends the extra vertices of each coefficient ray to the center, and folds the extra $R_1,X$ arms onto the first such arm. Precomposition is injective on homomorphisms out of $\pi_s$ because this map is onto.

## Depends on

- [The two star queries of the polynomial encoding](polynomial-query-stars.md)
- [Homomorphism count of a Boolean conjunctive query](boolean-query-count.md)

## Proof depends on

- [Containment, equivalence and homomorphisms of conjunctive queries](../cores-and-minimization/containment-equivalence-and-homomorphisms-of-conjunctive-queries.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §4.3, Lemma 12.
