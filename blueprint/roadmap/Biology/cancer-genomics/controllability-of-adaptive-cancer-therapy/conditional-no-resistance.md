# Conditional probability of no resistance

For a function `G` (the source's
`G(t) = F_{0j}(1, 1, 0, 0; t)`) and `G(∞) = limUnder atTop G`, the value
`p_s(t) = (G(t) - G(∞)) / (1 - G(∞))`. In Lean `limUnder atTop G` is an unspecified value when `G`
has no limit at `∞`, and `p_s(t) = 0` when `G(∞) = 1` (division by zero).

## Sources

- F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142, Materials and Methods, "Conditional time to resistance", Eq. (6).
