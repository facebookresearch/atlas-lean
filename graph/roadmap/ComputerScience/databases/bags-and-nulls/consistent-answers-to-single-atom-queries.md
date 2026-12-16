# Consistent answers to single-atom queries

Let $F$ be a set of facts, let $\kappa : F \to K$ be an arbitrary map giving each fact its key, and let $db \subseteq F$ be
an instance. Call a set of facts consistent if no two distinct facts in it have the same key. For a fact $f \in db$, the
block of $f$ in $db$ is the nonempty set $\{g \in db : \kappa(g) = \kappa(f)\}$, and a
[repair](repairs-and-consistent-query-answering-under-primary-keys.md) of $db$ is a maximal (under inclusion) consistent
subset of $db$. For every property $P$ of facts, every repair of $db$ contains a fact with property $P$ if and only if
there is an $f \in db$ whose block in $db$ consists only of facts with property $P$.

In particular, take a schema with one primary key per relation, and let the key $\kappa(f)$ of a fact be its relation
name together with its values at the key positions of that relation; the blocks are then the maximal sets of facts of
$db$ of one relation that agree on its key. Let $q$ be a Boolean query consisting of one atom $R(\vec s, \vec t)$, where $\vec s$ fills the key
positions and the terms are variables or constants. A fact is an instance of the atom if some substitution of its
variables maps the atom to the fact, and $q$ holds in a set of facts if the set contains an instance of the atom. Taking
for $P$ the property of being an instance of the atom, $q$ holds in every repair of $db$ if and only if some block of
$db$ consists only of instances of the atom.

## Sources

- P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering for conjunctive queries*, arXiv:1501.07864v1, Section 3, p. 3 (blocks, consistency and repairs). <https://arxiv.org/pdf/1501.07864v1>
- Derived here; proved in the linked Lean declaration.
