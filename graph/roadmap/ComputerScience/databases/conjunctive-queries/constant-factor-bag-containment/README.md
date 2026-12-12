# Constant-factor bag containment

Can one Boolean conjunctive query return at least $c$ times as many matches as another on every finite database in which two designated constants are distinct? Marcinkowski and Orda's [Theorem 1](constant-factor-undecidability.md) says that this is undecidable when the queries and $c$ are inputs, even without inequality atoms. The database relations themselves are sets: it is matches of the query that are counted with multiplicity.

The restriction on the constants matters. On the one-element database in which all atoms hold, every inequality-free Boolean conjunctive query has exactly one match. For $c>1$ the comparison therefore fails on this database regardless of the queries. For $c=1$ and unrestricted databases the comparison is ordinary bag containment of Boolean conjunctive queries, whose decidability the authors describe as open in §1.1.

Theorem 2 of the same paper states a different result: for inequality-free Boolean conjunctive queries $q_s,q_b$ and natural inputs $c,c'$, it is undecidable whether $c\,q_s(D)\le q_b(D)+c'$ for **all** databases $D$. The additive allowance replaces the restriction to non-trivial databases. The cited version defers the proof of Theorem 2. The construction below is the one proposed for Theorem 1; a proof of the full reduction remains an obligation.

## Reading the decision problem

- [Bag containment of Boolean conjunctive queries up to a constant factor is undecidable](constant-factor-undecidability.md)
- [Homomorphism count of a Boolean conjunctive query](boolean-query-count.md)
- [Non-trivial databases for bag containment](nontrivial-database.md)
- [Disjoint conjunction multiplies Boolean query counts](disjoint-query-product.md)

## From numbers to queries

- [Polynomial inputs to the bag-containment reduction](polynomial-input.md)
- [Undecidability of the restricted polynomial comparison](undecidable-polynomial-comparison.md)
- [The two star queries of the polynomial encoding](polynomial-query-stars.md)
- [The smaller star query has no more matches on any database](star-count-domination.md)
- [The ground arena for the query encoding](arena.md)
- [Correct, slightly incorrect, and seriously incorrect arena databases](arena-databases.md)
- [The numerical valuation read from a database](database-valuation.md)
- [Every numerical valuation occurs on a correct database](realizing-valuations.md)
- [Counting the variable arms of a monomial on a correct database](monomial-arms.md)

## Why incorrect databases matter

- [The relation-count penalty query](fact-penalty.md)
- [The relation-count penalty on the arena](fact-penalty-values.md)
- [The penalty bound when a counted relation gains a fact](extra-relation-fact.md)
- [The cycle-count penalty query](cycle-penalty.md)
- [Positivity of the cycle penalty on arena models](cycle-penalty-positive.md)
- [The cycle penalty is one on correct databases](cycle-penalty-correct.md)
- [The cycle penalty detects identified arena constants](cycle-penalty-identifications.md)

## Further background

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Some multi-stack machine has an undecidable halting set](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §§1.1–1.2, §2 and §4, and Appendices A–B.
