# Bag containment of conjunctive queries

Let $Q,Q'$ be conjunctive queries without constants and without inequalities, in which every head variable occurs in the body, over the same relational schema and with equal head arity. Write $M_Q(D,t)$ for the multiplicity of output tuple $t$ on a finite bag database $D$. Then $Q$ is **bag-contained** in $Q'$, written $Q\subseteq_b Q'$, if

$$
M_Q(D,t)\le M_{Q'}(D,t)
$$

for every such $D$ and every tuple $t$ of that arity. This quantifies over arbitrary natural fact multiplicities, not only zero and one. At arity zero there is a single comparison per database, for the empty tuple.

## Depends on

- [CQ](conjunctive-queries-and-the-chandra-merlin-theor/cq.md), for conjunctive queries without constants
- [Answer multiplicity of a conjunctive query on a bag database](output-multiplicity-on-a-bag-database.md)

## Proof depends on

None.

## Expansion

A good expansion starts by checking the definition against §4.1 of the source cited below, and relates it to containment under set semantics.

## Sources

- S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §4.1, p. 63 (not read; unverified).
