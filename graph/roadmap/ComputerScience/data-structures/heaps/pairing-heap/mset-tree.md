# Mset Tree

The multiset of labels of a binary tree, defined by
`msetTree .nil = 0` and
`msetTree (.node x l r) = {x} + msetTree l + msetTree r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms: A
Proof Assistant Approach*, ACM Books, 2025, `mset_tree`.)
