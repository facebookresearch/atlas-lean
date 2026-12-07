# Admissible elements (Definition 3)

For a flow network `N` and an edge list `l`, write
`A u w` for `ArcNetwork.IsArcWalk Prod.fst Prod.snd u w l`. Then `pathOrCycle` admits `l` when
either `A N.s N.t`, `l ≠ []` and the node list `N.s :: l.map Prod.snd` has no duplicate (an
`s`-`t` path), or, for some node `u`, `A u u`, `l ≠ []` and `l.map Prod.snd` has no duplicate (a
cycle). `trail` admits `l` when `A N.s N.t`, `l ≠ []` and `l` has no duplicate edge. `walk`
admits `l` when `A N.s N.t` and `l ≠ []`.

## Sources

- Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 2.1 and Definition 3.
