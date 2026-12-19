# The cycle penalty detects identified arena constants

If $D$ is non-trivial, satisfies $\mathrm{Arena}$, and is seriously incorrect, then

$$
\delta_b(D)\ge 2^c\ge c.
$$

## Proof sketch

If a vertex of the arena cycle is identified with $\mathfrak m$, the loop there permits an extra step around the cycle, giving a match of length $\ell+1$ other than the constant match. Non-triviality ensures that $\mathfrak v$ is still different from $\mathfrak m$. Otherwise two vertices of the cycle are identified away from $\mathfrak m$, giving a shorter closed walk. In either case one factor counts at least two matches and the other factors are positive.

## Depends on

- [Non-trivial databases for bag containment](nontrivial-database.md)
- [Correct, slightly incorrect, and seriously incorrect arena databases](arena-databases.md)
- [The cycle-count penalty query](cycle-penalty.md)

## Proof depends on

- [Positivity of the cycle penalty on arena models](cycle-penalty-positive.md)
- [Disjoint conjunction multiplies Boolean query counts](disjoint-query-product.md)
- [The ground arena for the query encoding](arena.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §4.6, Lemma 21.
