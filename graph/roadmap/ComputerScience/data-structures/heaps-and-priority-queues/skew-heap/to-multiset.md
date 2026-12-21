# To Multiset

The multiset of labels in a tree: `toMultiset .leaf = 0` and
`toMultiset (.node l a r) =
toMultiset l + ({a} : Multiset α) + toMultiset r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1, `mset_tree`.)
