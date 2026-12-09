# Is Valid Pair

A **valid descendant set pair** (Definition 1) for the character–state pairs `a = (c, i)`
and `b = (d, j)` (states in `Fin k`, `0` allowed): `a ≠ b`, the multi-state ancestry condition
(MSAC) `f⁺_p(D) - f⁺_p(D') ≥ 0` holds in every sample `p`, with `D` read as states of `c` and
`D'` as states of `d`, and `D' ⊊ D` when `c = d`. The **multi-state ancestry graph** `G_F`
(Definition 2) is the edge-labelled directed multigraph on the vertices `v(c,i)` (all `v(c,0)`
being the root) with one edge `v_a → v_b` labelled `(D, D')` for each valid pair; so
`IsValidPair F a b D D'` says that `(v_a, v_b)` with label `(D, D')` is an edge of `G_F`.

## Sources

- arXiv:1604.02605, Section 3.2, Definitions 1 and 2.
