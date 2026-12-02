# Epsilon-approximate rank of a sign matrix

For `F : X → Y → ℝ` with entries `±1`
and `0 ≤ ε < 1`, `approxRank F ε` is the least rank of a real matrix `M : X → Y → ℝ`
with `|M x y - F x y| ≤ ε` for every `x, y` (T. Lee and A. Shraibman, "Lower bounds in
communication complexity", *Foundations and Trends in Theoretical Computer Science* 3
(2009)). The finiteness hypotheses on `X` and `Y` are the source's standing matrix
setting: `Matrix.rank` needs finite columns.
