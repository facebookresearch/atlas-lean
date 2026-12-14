# Height

The height of a tree, counted in labelled nodes:
`height .leaf = 0` and
`height (.node l a r) = max (height l) (height r) + 1`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Chapter 4.)
