# Interval Sub

Inclusive interval substring `T[l..r]`, that is `T.extract l (r + 1)`: empty when
`r + 1 ≤ l` or `T.length ≤ l`, and cut off at the end of `T` when `T.length ≤ r`.
