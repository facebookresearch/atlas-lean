# Genealogy

The law of the genealogy of the kept tips of generation `T` of a planar Galton–Watson tree
with offspring law `ν`, started from one individual, each tip being kept independently with law
`keep` (`true` means kept). The genealogy is the empty list when no tip is kept, and otherwise the
list `[T, H₁, …, H_{K-1}]`, where `K` is the number of kept tips, read from left to right, and
`H_i` is the number of generations back to the most recent common ancestor of the `i - 1`-th and
the `i`-th kept tip. At depth `0` the root is the only tip. At depth `T + 1` the root has `k`
children with probability `ν k`, each the root of an independent tree of depth `T`, and the list is
the concatenation of their lists, each with its first entry replaced by `T + 1`: consecutive kept
tips in different children's trees coalesce at the root. The law is defined by this recursion; no
space of planar trees is constructed, so its reading as the law of the genealogy of a random tree
is the model, not a theorem.
