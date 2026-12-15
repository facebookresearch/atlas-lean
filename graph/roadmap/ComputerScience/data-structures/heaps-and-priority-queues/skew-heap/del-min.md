# Del Min

Remove the root of a tree: `delMin .leaf = .leaf` and
`delMin (.node l a r) = merge l r`. The removed root is a minimum
only when the input satisfies `heap`; without that invariant this is
only root removal. (T. Nipkow (ed.), *Functional Data Structures and
Algorithms*, 2025, §14.1.)
