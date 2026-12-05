# Right-hand side of the backward equations

For a vector
`F = (F_{00}, F_{01}, F_{10}, F_{11})` and a type `k = (i, j)` with division rate `b = b_{ij}`,
death rate `d = d_{ij}` and mutation probability `μ = mutationProb P k`, the value

`d + b (1 - μ) F_k² + b μ F_k F_{(1, j)} + v F_{(i, 1 - j)} - (d + b + v) F_k`.

## Sources

- F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142, Materials and Methods, "Generating function approach", Eq. (4).
