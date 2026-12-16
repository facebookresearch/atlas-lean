# Consistent answers to single-atom queries

Let $db$ be an instance, a set of facts, over a schema with one primary key per relation. Call a set of facts
consistent if no two distinct facts in it agree on the relation name and the key; a block of $db$ is a maximal set of
facts of $db$ of one relation that agree on its key, and a
[repair](repairs-and-consistent-query-answering-under-primary-keys.md) of $db$ is a maximal (under inclusion) consistent
subset of $db$. For every property $P$ of facts, every repair of $db$ contains a fact with property $P$ if and only if
some block of $db$ consists only of facts with property $P$.

In particular, let $q$ be a Boolean query consisting of one atom $R(\vec s, \vec t)$, where $\vec s$ fills the key
positions and the terms are variables or constants. A fact is an instance of the atom if some substitution of its
variables maps the atom to the fact, and $q$ holds in a set of facts if the set contains an instance of the atom. Taking
for $P$ the property of being an instance of the atom, $q$ holds in every repair of $db$ if and only if some block of
$db$ consists only of instances of the atom.

## Sources

- P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering for conjunctive queries*, arXiv:1501.07864v1, Section 3, p. 3 (blocks, consistency and repairs). <https://arxiv.org/pdf/1501.07864v1>
- Derived here; proved in the linked Lean declaration.
