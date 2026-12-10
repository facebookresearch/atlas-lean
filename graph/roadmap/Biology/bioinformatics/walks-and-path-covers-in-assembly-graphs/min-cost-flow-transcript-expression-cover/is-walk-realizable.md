# Realizable as one walk

`IsWalkRealizable s t W` says that some list `l` of ordered pairs
satisfies `ArcNetwork.IsArcWalk Prod.fst Prod.snd s t l` (an arc walk from `s` to `t` whose arcs
are the pairs themselves, with tail `e.1` and head `e.2`), `l ≠ []` and
`(l : Multiset (V × V)) = W`, so `l` traverses each `(u, v)` exactly `W.count (u, v)` times.

## Sources

- Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Lemma 2.
