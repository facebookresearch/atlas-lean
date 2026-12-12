# Correct, slightly incorrect, and seriously incorrect arena databases

Let $D$ be a database over $\Sigma$ satisfying $\mathrm{Arena}$. Remove the $X$-facts to form its $\Sigma_0$-reduct, as in Definition 13. The source distinguishes three cases:

- $D$ is **correct** if the reduct equals $D_{\mathrm{Arena}}$.
- It is **slightly incorrect** if it is not correct but the reduct contains $D_{\mathrm{Arena}}$ as a substructure in the sense of inclusion of facts used there.
- It is **seriously incorrect** if neither condition holds: some distinct constants of the canonical arena have been identified in $D$.

This classification is only for databases satisfying the ground query.

## Depends on

- [The ground arena for the query encoding](arena.md)

## Proof depends on

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §4.4, Definition 13 and its following explanation.
