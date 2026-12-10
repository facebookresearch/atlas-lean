# Next-day incidence law of the renewal model

For a reproduction number `R`, the law of the
count of day `j + 1` given the counts `x_0, …, x_j` of the days `0, …, j`: the Poisson law of mean
`Λ_{j+1} R`, where `Λ_{j+1} = ∑_{u=1}^{j} x_{j+1-u} w_u` is the total infectiousness of the curve
that is `x` up to day `j` and `0` after, and a negative mean is read as `0`. The count of day `0` is
not read.

## Sources

- Parag, Donnelly, Jha and Thompson (2020), Methods (`I_s ∼ Poiss(R_{s-1} Λ_s)`), here with a reproduction number that does not depend on the day; reading a negative mean as `0` is original to this formalization.
