# First Detected Pair eq some iff

The result is `some (a, b)` exactly when `(a, b)` has a consecutive occurrence in `xs`
with `0 < a.frequency` and `1/10 < b.frequency`, and every adjacent pair before that
occurrence fails at least one of these two inequalities.
