# Unary Transformation Problem

For fixed `f`, decode the input as two profiles `u`, `v` and a budget `k`, reading each unary
natural-number field by its bit length. Reject a failed parse. Accept exactly when the profiles
are nonempty and equally long, both are positive if `positiveOnly` is set, and their minimum
transformation cost is at most `k`, allowing only deletions if `deletionsOnly` is set. The cost
and distance are those of the shared copy-number model; allowing only deletions gives every event
with a nonnegative increment cost `⊤`.
