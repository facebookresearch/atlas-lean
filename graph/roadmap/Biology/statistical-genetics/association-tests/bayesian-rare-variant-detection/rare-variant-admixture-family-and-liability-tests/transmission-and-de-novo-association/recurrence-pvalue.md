# Recurrence PValue

`recurrencePValue N μ k = (poissonMeasure (2 * N * μ)).real (Set.Ici k)`: the inclusive
upper tail `P(X ≥ k)` for `X` Poisson with mean `2Nμ`.
