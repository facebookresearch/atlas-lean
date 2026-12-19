# The numerical valuation read from a database

For a database $D$ over $\Sigma$ satisfying $\mathrm{Arena}$, the valuation read from $D$ assigns to $x_i$ the number of outgoing $X$-edges from the interpretation of $b_i$:

$$
\Xi_D(x_i)=(\exists z\,X(b_i,z))(D).
$$

This is a Boolean query count, so a vertex with no outgoing $X$-edges contributes zero.

## Depends on

- [The ground arena for the query encoding](arena.md)
- [Polynomial inputs to the bag-containment reduction](polynomial-input.md)
- [Homomorphism count of a Boolean conjunctive query](boolean-query-count.md)

## Proof depends on

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §4.4, Definition 14.
