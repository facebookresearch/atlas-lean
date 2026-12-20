# Num Nodes trees

For every `hs : List (Hp α)`,
`numNodes (trees hs) = szList hs` in `ℕ`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, §23.3,
where `sz hs = |trees hs|` is given as an alternative definition;
here `szList` is defined recursively, so the declaration is this
proved equation.)
