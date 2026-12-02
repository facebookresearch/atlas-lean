# Bounded-error query complexity `Q_ε(f)`

For a promise domain `D` of Boolean inputs and
`f : (ι → Bool) → Bool`, the least `T` such that some `T`-query algorithm with the bit oracle
and a finite workspace computes `f` on `D` with error at most `ε`; `⊤` when there is none.
When `ι` is empty, `(ι × Bool) × W` is empty for every workspace `W`, so no such algorithm
exists and the value is `⊤`, even for a constant function; this is the empty-index boundary
of the register encoding; the usual query-complexity reading takes the index type nonempty.
