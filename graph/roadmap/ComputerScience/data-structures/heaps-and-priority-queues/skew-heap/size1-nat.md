# Size1 Nat

The natural-number size convention defined recursively by
`size1Nat .leaf = 1` and
`size1Nat (.node l a r) = size1Nat l + size1Nat r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
Chapter 4.)
