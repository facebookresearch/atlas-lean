# Embedded chain on the monomorphic states

For a finite set `ι` of `d` strategies, a
mutation probability `μ` and numbers `ρ i j`, the matrix `M` on `ι` with
`M(j, i) = (μ / d) ρ i j` for `i ≠ j` and `M(j, j) = 1 - (μ / d) ∑_{i ≠ j} ρ i j`. Its row `j` is
the state where all individuals play `j`, and `ρ i j` is read as the fixation probability of a
single `i` mutant in a resident `j` population. The definition accepts any real `μ` and `ρ`, and
does not read the diagonal `ρ j j`.

## Sources

- B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Supporting Information, Section 2, Eq. (2), with the uniform mutation kernel; their `φ j i` is `ρ i j` here.
