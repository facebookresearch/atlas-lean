# Valid network history

**Valid network history** (Patro et al., *Algorithms Mol. Biol.* 7 (2012), 25, Methods,
Eqs. (1) and (2)). There are creation times `c u` and duplication times `d u` with `c u < d u` for
every node, where `d u = ⊤` (`∞`) exactly for the Present leaves and `d u = c v` for each child `v`
of `u`, and a time `t {u, w}` for every flip edge with `c u ≤ t {u, w} < d u` and
`c w ≤ t {u, w} < d w`: each interaction event happens while both of its endpoints exist.
