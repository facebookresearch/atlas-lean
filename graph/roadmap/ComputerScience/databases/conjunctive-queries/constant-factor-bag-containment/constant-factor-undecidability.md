# Bag containment of Boolean conjunctive queries up to a constant factor is undecidable

No algorithm decides the following problem. The inputs are two Boolean conjunctive queries $\phi_s,\phi_b$ **without inequalities** and a natural number $c$. Does

$$
c\,\phi_s(D)\le\phi_b(D)
$$

hold for every non-trivial finite database $D$? Here $\phi(D)$ counts homomorphisms from the canonical structure of $\phi$ to $D$, and non-triviality means that the designated constants $\mathfrak m,\mathfrak v$ have distinct interpretations. The factor $c$ is an input, not a fixed constant common to all instances.

## Expansion

The unresolved proof obligation is a reduction from the restricted polynomial comparison to this decision problem. The route proposed in §4 needs both a faithful count of the entire polynomial on correct databases and a bound covering every incorrect non-trivial database. The linked variable-arm count and the penalty estimate for a relation that gains a fact do not by themselves establish that reduction.

## Depends on

- [Homomorphism count of a Boolean conjunctive query](boolean-query-count.md)
- [Non-trivial databases for bag containment](nontrivial-database.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the restricted polynomial comparison](undecidable-polynomial-comparison.md)
- [Every numerical valuation occurs on a correct database](realizing-valuations.md)
- [Counting the variable arms of a monomial on a correct database](monomial-arms.md)
- [The smaller star query has no more matches on any database](star-count-domination.md)
- [The relation-count penalty on the arena](fact-penalty-values.md)
- [The penalty bound when a counted relation gains a fact](extra-relation-fact.md)
- [Positivity of the cycle penalty on arena models](cycle-penalty-positive.md)
- [The cycle penalty is one on correct databases](cycle-penalty-correct.md)
- [The cycle penalty detects identified arena constants](cycle-penalty-identifications.md)
- [Disjoint conjunction multiplies Boolean query counts](disjoint-query-product.md)
- [The ground arena for the query encoding](arena.md)
- [The two star queries of the polynomial encoding](polynomial-query-stars.md)
- [The relation-count penalty query](fact-penalty.md)
- [The cycle-count penalty query](cycle-penalty.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), Theorem 1 (§1.2) and §§4.1–4.7.
