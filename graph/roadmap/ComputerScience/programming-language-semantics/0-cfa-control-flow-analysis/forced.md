# The tokens forced into a variable

Given an assignment `σ`, the constraints `cs` force
the token `t` into the variable `x` when `cs` contains `mem t x`, or when `cs` contains some
`cond t' x' y x` with `t' ∈ σ x'` and `t ∈ σ y`.
