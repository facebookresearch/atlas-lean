# Amortized cost of `splayMax` is at most `3 log₂ n + 1`

Splaying the maximum
to the root costs, in the amortized sense, at most `3 log₂ n + 1` on an `n`-node
search tree in this file's rotation-based cost model (rotations, or 1 if none;
`potential` sums `log₂` of subtree sizes): `splayMax t` is `splay a t` for the
maximum key `a`, and the access lemma applies. This is the repo's analogue of the
FDSA/AFP `A_splay_max` bound, not FDSA's statement: AFP's `A_splay_max_ub3`
states `3 * φ t + 1`, with `φ t = log₂ (size1 t)`.
