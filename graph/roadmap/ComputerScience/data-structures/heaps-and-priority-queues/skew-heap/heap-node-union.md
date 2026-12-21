# Heap node union

For all trees `l` and `r` and every label `a`,
`heap (.node l a r) ↔
(∀ x ∈ toSet l ∪ toSet r, a ≤ x) ∧ heap l ∧ heap r`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1.)
