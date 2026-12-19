# Disjoint conjunction multiplies Boolean query counts

For Boolean conjunctive queries $q,r$, write $q\mathbin{\bar\wedge} r$ for conjunction after making their variables disjoint; constants keep their names. On every finite database $D$,

$$
(q\mathbin{\bar\wedge}r)(D)=q(D)r(D).
$$

The notation $q^{\uparrow k}$, for $k\in\mathbb N$, denotes the disjoint conjunction of $k$ copies of $q$; its count is $q(D)^k$.

## Depends on

- [Homomorphism count of a Boolean conjunctive query](boolean-query-count.md)

## Proof depends on

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §2.2, Lemma 1 and Definition 2.
