# Nonnegativity of solutions (Theorem 2.1, positivity part)

Let `P` have nonnegative
recruitment rates (`0 ≤ P.recruit j`), a nonnegative transmission matrix (`0 ≤ P.contact j m`)
and PrEP fractions at most `1` (`P.prep j ≤ 1`). Let `I` be a convex set of times and `x` a
solution of system (2) on `I` (`HasDerivAt x (field P (x t)) t` for `t ∈ I`) along which every
group is nonempty (`0 < groupSize (x t) m` for `t ∈ I`). If every entry of `x t₀` is
nonnegative for some `t₀ ∈ I`, then every entry of `x t` is nonnegative for every `t ∈ I` with
`t₀ ≤ t`.
