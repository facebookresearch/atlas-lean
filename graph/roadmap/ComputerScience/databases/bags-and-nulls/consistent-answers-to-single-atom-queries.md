# Consistent answers to single-atom queries

Let $q$ be a Boolean query consisting of one atom $R(\vec s, \vec t)$, where $\vec s$ fills the key positions and the terms
are variables or constants; a fact is an instance of the atom if some substitution of its variables maps the atom to the
fact. For every instance $db$ over a schema with one primary key per relation, $q$ holds in every
[repair](repairs-and-consistent-query-answering-under-primary-keys.md) of $db$ if and only if some $R$-block of $db$
consists only of instances of the atom. More generally, for every property $P$ of facts, every repair of $db$ contains a
fact with property $P$ if and only if some block of $db$ consists only of facts with property $P$.

## Proof

A repair satisfies $q$ exactly when it contains an instance of the atom. If some block consists only of instances, every repair contains one of its
facts. If no block qualifies, choose from every $R$-block a fact that is not an instance and one fact from every other block: this is a repair with no
instance, so $q$ fails there.

## Sources

- P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering for conjunctive queries*, arXiv:1501.07864v1, Section 3 (blocks, repairs and CERTAINTY(q)). Background reference. <https://arxiv.org/pdf/1501.07864v1>
