# Merge

Merge two possibly empty heaps, for `[LinearOrder α]`, by the cases
`merge none ho = ho`, `merge (some h) none = some h`, and
`merge (some h1) (some h2) = some (link h1 h2)`. There is no invariant
premise; the tie convention in the last case is `link`'s.
