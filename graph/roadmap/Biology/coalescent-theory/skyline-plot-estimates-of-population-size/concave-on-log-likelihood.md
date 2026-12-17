# Joint concavity of the skygrid log-likelihood

`γ ↦ log (likelihood x g γ)` is concave on
`Fin (M + 1) → ℝ`. Here the cell of a time `t` is the number of grid points `x i < t`, and
`likelihood x g γ` is the multilocus likelihood, the product, over the loci `j`, the intervals `I`
of the genealogy `g j` and the grid cells `l`, of the factors
`(C(n, 2) / exp (γ l)) ^ δ * exp (-C(n, 2) Δ / exp (γ l))`, where `n` is the number of lineages of
`I`, `Δ` the length of the part of `(I.start, I.stop]` in the cell `l`, and `δ = 1` if `I` ends in a
coalescence and `I.stop` lies in the cell `l`, `δ = 0` otherwise.
