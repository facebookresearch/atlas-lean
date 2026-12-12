# Standing conditions on the grid parameters

`GridParams U us δ ζ m` holds when
`1 < us < U`, `m > 0`, `0 < ζ ≤ 1/4`, the mesh `h = (U - us)/m` satisfies `h ≤ ζ` and
`h · 2/(us² - 1) ≤ ζ`, `0 < δ ≤ 1/(U + 1)`, and `δ + (1 + ζ)² alaeiQ us ≤ 1`. They make the grid
instance feasible for (P3) (`GridParams.feasible`, `GridParams.capacity`); `exists_feasible_ge`
chooses parameters satisfying them.
