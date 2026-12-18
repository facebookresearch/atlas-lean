# Center-star ratio form

**Center-star ratio form** (Gusfield 1993, Theorem 3.1): under `hdiag` (zero self-costs
`s x x = 0`, including `s none none = 0`), `htria`, `hsymm`, `hk : 2 ≤ k`, the lower-bound
property `hD_le` of `pairDist` (unlike `centerStar_bound`, attainment `hD_att` is not required),
the center selection rule `hcenter`, the induced-cost equality
`hproj : ∀ i, inducedValue s Ac c i = D (X c) (X i)` (`Ac` need not erase to `X`), any valid
comparator alignment `Astar` erasing to `X` (`hstar`; optimality is a special case), and
positivity of that comparator's value `0 < V(Astar)` (`hpos`), we have
`V(Ac) / V(Astar) ≤ 2 * (k - 1) / k < 2`.

## Sources

- Gusfield (1993), Theorem 3.1.
