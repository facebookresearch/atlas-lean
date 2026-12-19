# Fagin: domain-key normal form is free of insertion and deletion anomalies

Fagin defined domain-key normal form, in which every constraint follows from domain and key constraints, gave formal definitions of insertion and deletion anomalies, and proved that a relation schema is in domain-key normal form exactly when it has neither kind of anomaly.

**Theorem (Fagin, 1981).** A *relation schema* is a pair $\langle U, \Gamma \rangle$ of a finite attribute set $U$ and a set $\Gamma$ of constraints, each a sentence about a single finite relation over $U$; a finite relation over $U$ is *legal* if it satisfies $\Gamma$. Assume that at least one legal relation exists. A *domain dependency* $\mathrm{IN}(A, S)$ says that every value in column $A$ lies in the set $S$; a *key dependency* $\mathrm{KEY}(K)$, $K \subseteq U$, says that no two distinct tuples agree on $K$. Let $\Gamma_{DK}$ be the set of all domain and key dependencies implied by $\Gamma$ (over finite relations), not only those listed in $\Gamma$. The schema is in *domain-key normal form* if every constraint of $\Gamma$ is implied by $\Gamma_{DK}$. It has an *insertion anomaly* if there are a legal relation $r$ and a tuple $t$ such that $r \cup \{t\}$ satisfies $\Gamma_{DK}$ but is not legal, and a *deletion anomaly* if there are a legal relation $r$ and $t \in r$ such that $r \setminus \{t\}$ is not legal. Then the schema is in domain-key normal form if and only if it has no insertion anomaly and no deletion anomaly. The assumption is needed: for $\Gamma = \{\bot\}$ there is no legal relation, both anomalies are vacuously absent, and yet $\Gamma_{DK}$, satisfied by the empty relation, does not imply $\bot$.

## Expansion

If the schema is in domain-key normal form, a relation is legal exactly when it satisfies $\Gamma_{DK}$; domain and key dependencies are preserved under removing tuples, so there is no deletion anomaly, and an insertion that satisfies $\Gamma_{DK}$ yields a legal relation, so there is no insertion anomaly. Conversely, assume no anomalies. Starting from a legal relation and deleting its tuples one at a time, the absence of deletion anomalies keeps every intermediate relation legal, so the empty relation is legal. Now let $s$ be any finite relation satisfying $\Gamma_{DK}$ and insert its tuples into the empty relation one at a time: each intermediate relation is a subset of $s$ and therefore satisfies $\Gamma_{DK}$, so by the absence of insertion anomalies each is legal, and so is $s$. Hence $\Gamma_{DK}$ implies $\Gamma$ over finite relations.

Key unstated prerequisites needed before this node is ready for formalization:

- Domain and key dependencies, their preservation under subsets, and the implied set $\Gamma_{DK}$.
- The definitions of insertion and deletion anomalies relative to $\Gamma_{DK}$.
- The tuple-by-tuple deletion and insertion argument starting from a legal relation.

## Depends on

- [Boyce–Codd normal form](is-bcnf.md)

## Proof depends on

- [Boyce–Codd normal form](is-bcnf.md)
- [Project-join normal form implies fourth normal form, which implies BCNF](../dependencies-and-the-chase/multivalued-and-join-dependencies/pjnf-implies-4nf-implies-bcnf.md)

## Sources

- R. Fagin, "A normal form for relational databases that is based on domains and keys", ACM Transactions on Database Systems 6(3) (1981), pp. 387–415, [doi:10.1145/319587.319592](https://doi.org/10.1145/319587.319592) (definitions of DK/NF and of insertion and deletion anomalies, and the theorem that DK/NF is equivalent to the absence of both anomalies).
