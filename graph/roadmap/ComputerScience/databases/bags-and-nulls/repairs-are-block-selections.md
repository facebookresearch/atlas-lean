# Repairs are block selections

Let $F$ be a set of facts, let $\kappa : F \to K$ be an arbitrary map giving each fact its key, and let $db \subseteq F$ be
an instance. Call a set of facts consistent if no two distinct facts in it have the same key. For a fact $f \in db$, the
block of $f$ in $db$ is the nonempty set $\{g \in db : \kappa(g) = \kappa(f)\}$. A set $r$ of facts is a maximal (under
inclusion) consistent subset of $db$ (a [repair](repairs-and-consistent-query-answering-under-primary-keys.md)) if and
only if $r \subseteq db$ and $r$ contains exactly one fact of the block of every $f \in db$.

For a schema with one primary key per relation, the key $\kappa(f)$ of a fact is its relation name together with its
values at the key positions of that relation, and the blocks are the maximal sets of facts of $db$ of one relation that
agree on its key.

## Sources

- P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering for conjunctive queries*, arXiv:1501.07864v1, Section 3, p. 3 (relation-and-key classes, consistency and inclusion-maximal repairs), and Section 1, p. 1 (a repair described as a choice of one fact from each block). <https://arxiv.org/pdf/1501.07864v1>
- The equivalence is derived here; proved in the linked Lean declaration.
