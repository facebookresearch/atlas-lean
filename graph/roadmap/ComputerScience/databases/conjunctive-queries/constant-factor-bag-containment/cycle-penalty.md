# The cycle-count penalty query

Let $\ell=m+n+2$ be the length of the distinguished directed cycle of the arena, and put $L=\{1,\ldots,\ell-1\}\cup\{\ell+1\}$. For $h\in L$, let $C_h$ be the Boolean query with atoms $E(z_i,z_{i+1})$ for $1\le i\le h$, where $z_{h+1}=z_1$. In particular $C_1$ asks for a loop. With $c$ the output multiplier of the reduction, define $\delta_b$ to be the $c$-fold disjoint conjunction of the disjoint conjunction of all the $C_h$. Thus its value is

$$
\delta_b(D)=\left(\prod_{h\in L} C_h(D)\right)^c.
$$

Each $C_h(D)$ counts homomorphisms, not distinct image cycles.

## Depends on

- [The ground arena for the query encoding](arena.md)
- [The relation-count penalty query](fact-penalty.md)
- [Disjoint conjunction multiplies Boolean query counts](disjoint-query-product.md)

## Proof depends on

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §4.6, definition before Lemma 19.
