# Repairs are block selections

Let $db$ be an instance, a set of facts, over a schema with one primary key per relation, and call a set of facts
consistent if no two distinct facts in it agree on the relation name and the key. A block of $db$ is a maximal set of facts
of $db$ of one relation that agree on its key. A subinstance $r \subseteq db$ is a maximal (under inclusion) consistent
subset of $db$ (a [repair](repairs-and-consistent-query-answering-under-primary-keys.md)) if and only if $r$ contains
exactly one fact of every block of $db$.

## Sources

- P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering for conjunctive queries*, arXiv:1501.07864v1, Section 3, p. 3 (a block is a maximal set of key-equal facts; a repair is a maximal consistent subset), and Section 1, p. 1 (a repair described as a choice of one fact from each block). <https://arxiv.org/pdf/1501.07864v1>
- The equivalence is derived here; proved in the linked Lean declaration.
