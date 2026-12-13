# Walk Step

One move of Algorithm 1 of T. M. W. Nye, "Convergence of random walks to Brownian motion on
cubical complexes" (arXiv:1508.02906): the input `(k, δ, ξ)` moves coordinate `k` of the current
cube by `δ`. If the new coordinate stays in `[0,1]`, the cell is kept; if it leaves `[0,1]` through
the side face `(k, 0)` or `(k, 1)` by at most one unit, the coordinate is reflected back once and
the walk continues, through the atlas identification, in the incident top cell with index
`⌊ξ d⌋ mod d` among the `d` top cells incident to that face, the current cell included; for `ξ`
uniform on `[0,1)` this choice is uniform. An increment that would cross more than one face leaves
the state unchanged, so the update is total.
