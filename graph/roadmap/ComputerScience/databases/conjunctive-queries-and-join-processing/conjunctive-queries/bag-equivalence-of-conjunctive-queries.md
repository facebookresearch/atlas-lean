# Bag equivalence of conjunctive queries

For conjunctive queries $Q,Q'$ without constants and without inequalities, in which every head variable occurs in the body, over a common schema and with the same output arity, **bag equivalence** means mutual bag containment:

$$
Q\equiv_b Q'\quad\Longleftrightarrow\quad Q\subseteq_b Q'\ \text{and}\ Q'\subseteq_b Q.
$$

In other words, the two output multiplicities agree at each tuple on every finite bag database, including the empty tuple for Boolean queries.

## Depends on

- [Bag containment of conjunctive queries](bag-containment-of-conjunctive-queries.md)

## Proof depends on

None.

## Expansion

A good expansion starts by checking the definition against §5 of the source cited below, p. 65, where it precedes Theorem 5.2.

## Sources

- S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, p. 65 (not read; unverified).
