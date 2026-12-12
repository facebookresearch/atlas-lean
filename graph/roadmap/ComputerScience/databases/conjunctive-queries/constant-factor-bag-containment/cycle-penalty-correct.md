# The cycle penalty is one on correct databases

For a correct database $D$, the cycle penalty satisfies $\delta_b(D)=1$. In its $E$-relation the arena has a loop and a separate cycle of length $\ell$. None of the lengths $1,\ldots,\ell-1,\ell+1$ allows a cycle query to map into that $\ell$-cycle; the loop supplies the unique homomorphism for each length.

## Depends on

- [Correct, slightly incorrect, and seriously incorrect arena databases](arena-databases.md)
- [The cycle-count penalty query](cycle-penalty.md)

## Proof depends on

- [Disjoint conjunction multiplies Boolean query counts](disjoint-query-product.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §4.6, Lemma 20.
