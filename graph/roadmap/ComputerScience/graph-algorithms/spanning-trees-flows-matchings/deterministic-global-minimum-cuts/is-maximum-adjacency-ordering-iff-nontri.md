# Only nontrivial maximum adjacency comparisons are needed

Let `V` be a finite vertex
type with decidable equality, `f` a real set function, and `order : Fin (n + 2) ≃ V`. An
ordering with designated pair `pendent` is maximum adjacency precisely when `f` is symmetric
and submodular, `pendent` is the ordered pair of its last two vertices, and the score inequality
holds at each positive position `i` against each strictly later position `j`. A comparison
against the same position is reflexive, and at position zero all scores vanish.
