# Bound on the total population (Theorem 2.1, boundedness part)

Let `0 < P.mu`, and let
`P` have nonnegative recruitment rates, nonnegative disease-induced death rates
(`0 ≤ P.delta j`), a nonnegative transmission matrix and PrEP fractions at most `1`. Let `x` be a
solution of system (2) on a convex set `I` of times along which every group is nonempty, and let
`t₀ ∈ I` with every entry of `x t₀` nonnegative. Then for every `t ∈ I` with `t₀ ≤ t`, writing
`Π = ∑_j P.recruit j`, `totalPop (x t) ≤ Π / P.mu + (totalPop (x t₀) - Π / P.mu) * exp (-(P.mu *
(t - t₀)))`.
