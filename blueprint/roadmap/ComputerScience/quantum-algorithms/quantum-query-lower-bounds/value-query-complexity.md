# Bounded-error value query complexity

For a promise domain `D` of inputs
`x : ι → Fin m` and `f : (ι → Fin m) → Bool`, the least `T` such that some `T`-query algorithm
with the value oracle `valueOracle k` and a finite workspace computes `f` on `D` with error at
most `ε`; `⊤` when there is none.
When `ι` is empty, `(ι × (Fin k → Bool)) × W` is empty for every workspace `W`, so no
such algorithm exists and the value is `⊤`, even for a constant function; this is the
empty-index boundary of the register encoding; the usual query-complexity reading
takes the index type nonempty.
