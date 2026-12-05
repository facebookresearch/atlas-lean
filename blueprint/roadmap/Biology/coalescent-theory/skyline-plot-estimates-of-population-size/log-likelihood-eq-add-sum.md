# The skygrid log-likelihood, grouped by grid cell

If `coalConstant g ≠ 0`, then
`log (likelihood x g γ) = log (coalConstant g) + ∑_k (-(c_k γ_k) - β_k exp (-γ_k))`. Here the cell
of a time `t` is the number of grid points `x i < t`; `likelihood x g γ` is the multilocus
likelihood, the product, over the loci `j`, the intervals `I` of the genealogy `g j` and the grid
cells `l`, of the factors `(C(n, 2) / exp (γ l)) ^ δ * exp (-C(n, 2) Δ / exp (γ l))`, where `n` is
the number of lineages of `I`, `Δ` the length of the part of `(I.start, I.stop]` in the cell `l`,
and `δ = 1` if `I` ends in a coalescence and `I.stop` lies in the cell `l`, `δ = 0` otherwise;
`c_k = coalCount x g k` is the number of intervals `I` of all loci that end in a coalescence and
whose end `I.stop` lies in the cell `k`; `β_k = exposure x g k` is the sum, over the intervals `I`
of all loci, of `C(n, 2)` times the length of the part of `(I.start, I.stop]` in the cell `k`, `n`
being the number of lineages of `I`; and `coalConstant g` is the product of `C(n, 2)` over the
intervals of all loci that end in a coalescence, `n` being their number of lineages.
