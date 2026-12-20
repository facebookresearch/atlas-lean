# Repairs are block selections

Let $db$ be a finite instance over a schema with one primary key per relation, and call a set of facts consistent if no two distinct facts
in it agree on the relation name and the key. Agreeing on the relation name and the key is an equivalence relation on the facts of $db$, and a block of $db$ is one of its equivalence classes; blocks are nonempty, so the empty instance has no block. A subinstance $r \subseteq db$ is a maximal (under inclusion) consistent subset of $db$ if and only if
$r$ contains exactly one fact of every block of $db$.

## Proof

Facts in different blocks never conflict, and two facts in the same block always do. A consistent subset therefore contains at most one fact
per block; if it misses a block, adding any fact of that block keeps it consistent, so it is not maximal. Conversely, a subset with exactly one fact
per block is consistent, and adding any other fact of $db$ puts two facts in one block.

## Depends on

- [Blocks and repairs under primary keys](consistent-query-answering-under-primary-keys/blocks-and-repairs-under-primary-keys.md)

## Sources

- P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering for conjunctive queries*, arXiv:1501.07864v1, Section 3 (a block is a maximal set of key-equal facts; a repair is a maximal consistent subset). <https://arxiv.org/pdf/1501.07864v1>
- J. Wijsen, *Foundations of query answering on inconsistent databases*, SIGMOD Record 48(3), 2019, Section 5.1 (blocks as the equivalence classes of key-equality; every repair picks exactly one fact from each block), p. 12. <https://sigmodrecord.org/publications/sigmodRecord/1909/pdfs/03_Principles_Wijsen.pdf>
