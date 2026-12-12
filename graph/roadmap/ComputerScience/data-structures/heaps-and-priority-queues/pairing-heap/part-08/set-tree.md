# Set Tree

The set of labels of a binary tree, defined by
`setTree .nil = ∅` and
`setTree (.node x l r) = {x} ∪ setTree l ∪ setTree r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms: A
Proof Assistant Approach*, ACM Books, 2025, Chapter 4, §4.1,
`set_tree`.)
