# Stable hash tables

Consider a dynamic hash table whose states $s$ each give a [table](table.md): a finite array of slots, each empty or holding a key of a universe $U$ with an associated value, every key occurring in at most one slot. Its operations form a transition relation between states, labelled by a key $x \in U$ for an operation on $x$ (such as an insertion, a deletion or an update) and by a separate label for a resize (including one that keeps the capacity). The table, storing at most $n$ keys, is *stable* if every state stores at most $n$ distinct keys ([key count](key-count.md)) and, across every operation other than a resize, every key stored at an array index before the operation and still stored after it is stored at the [same index](at.md), its associated value possibly changed. So between resizes, insertions and deletions of other keys never move a stored key. The transition relation itself is not assumed to have any property.

## Remarks

The table's *load factor* is the number of stored keys divided by the number of slots, read as $0$ for an array with no slots ([Load factor](load-factor.md)).

## Sources

- Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini, "Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once", Journal of the ACM 70(6) (2023), arXiv:2109.04548, §1.1.
