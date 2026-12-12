# To Set

The set of labels in a tree, defined recursively by
`toSet .leaf = ∅` and `toSet (.node l a r) = toSet l ∪ {a} ∪ toSet r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Chapter 4, `set_tree`.)
