# Mutation times

For the mutation rate `ν`, the `j`-th mutation time of the potential cell
`c` is `birthTime c + ∑_{l=0}^{j} (-ln U_{c,l}) / ν`, where `U_{c,l}` are the clock coordinates
of `c` (with `ln 0 = 0` and real division by `ν`).
