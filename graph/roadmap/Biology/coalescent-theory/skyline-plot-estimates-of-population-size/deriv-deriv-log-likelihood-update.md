# Second derivative of the skygrid log-likelihood in one log population size

If every
interval that ends in a coalescence has at least two lineages, then for every grid cell `k` the
second derivative of `t ↦ log (likelihood x g (Function.update γ k t))` at `t` is `-(β_k exp (-t))`.
Here the cell of a time `t` is the number of grid points `x i < t`; `likelihood x g γ` is the
multilocus likelihood, the product, over the loci `j`, the intervals `I` of the genealogy `g j` and
the grid cells `l`, of the factors `(C(n, 2) / exp (γ l)) ^ δ * exp (-C(n, 2) Δ / exp (γ l))`, where
`n` is the number of lineages of `I`, `Δ` the length of the part of `(I.start, I.stop]` in the cell
`l`, and `δ = 1` if `I` ends in a coalescence and `I.stop` lies in the cell `l`, `δ = 0` otherwise;
and `β_k = exposure x g k` is the sum, over the intervals `I` of all loci, of `C(n, 2)` times the
length of the part of `(I.start, I.stop]` in the cell `k`, `n` being the number of lineages of `I`.
