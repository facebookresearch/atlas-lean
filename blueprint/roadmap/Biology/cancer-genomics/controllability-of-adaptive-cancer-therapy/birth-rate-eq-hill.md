# Division rates through the Hill fraction

For parameters in the ranges of
`Params.IsValid`, the division rate of a type-`(i, j)` cell is `β_j (1 - i s) (1 - h)` for the
Hill fraction `h = D_j^m / ((ρ^i IC₅₀)^m + D_j^m)` (`GoldbeterKoshland.hill`).

## Sources

- F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142, Materials and Methods, "Minimal model", Eq. (3) (a Hill function for the drug response).
