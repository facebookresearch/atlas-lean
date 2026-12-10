# Position-stable hash tables

Define the predicate for a dynamic array hash table storing at
most `n` keys from `U` to be stable: every state respects the key bound, and across every
operation other than a resize, every key stored at an array index that is still stored after
the operation is stored at the same index, its associated value possibly changed. So a stored
key keeps its index until it is deleted or the table is resized.

States have arbitrary finite arrays, with key uniqueness as their only invariant. A transition
labelled `some key` is an operation on `key`, such as an insertion, a deletion or an update;
`none` marks a resize, including a resize that leaves the capacity unchanged. The requested
predicate is specified directly, without assuming stability of the transition relation.

## Sources

- Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, and Guido Tagliavini, "Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once", Journal of the ACM 70(6) (2023), arXiv:2109.04548, §1.1.
