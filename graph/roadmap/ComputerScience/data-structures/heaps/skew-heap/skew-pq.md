# Skew PQ

The skew-heap priority queue over a linearly ordered type. Its
empty queue is `.leaf`; its operations are `insert`, `delMin`, and
the root-inspection `getMin`; its abstraction is `toMultiset`; and
its invariant is `heap`. In particular, the concrete empty queue's
`getMin` is `none`, while the abstract deletion and minimum clauses
apply only to heap-ordered trees with nonempty multiset.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1 and Chapter 22.)
