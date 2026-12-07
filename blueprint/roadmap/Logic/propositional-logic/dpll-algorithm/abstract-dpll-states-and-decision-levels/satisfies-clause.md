# Clause satisfaction by a partial assignment

A consistent partial assignment `σ`
assigns `none` to unset variables and `some b` to a variable assigned Boolean value `b`.
It satisfies a clause if the clause contains a literal `(x, b)` with `σ x = some b`. This is
the model semantics of §2.1.
