# The state of a run against a lazy table when its counter reaches `p`

Run `c` as
`runLazy t d n T c` does, from counter `n` with the table `T`. If the counter reaches `p`, the
result is `some (T', c')`: `T'` is the table at that moment, which records the answers given so
far, and `c'` is the rest of the computation, which asks its next query, if any, at counter `p`.
The result is `none` if the run stops before: it outputs, or it asks a fresh query when the tape
is exhausted.
