# Heap

Heap order on a tree over a linearly ordered type:
`heap .leaf` is `True`, and `heap (.node l a r)` says that `l` and
`r` are heap-ordered, every label in `toSet l` is at least `a`, and
every label in `toSet r` is at least `a`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1.)
