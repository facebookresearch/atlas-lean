# Sampling noise

Functions from `ℕ × Fin 3` to `[0,1]` (`unitInterval`),
one triple of coordinates per binary-tree vertex rooted at `0`. Coordinate `(a, 0)`
is the event clock of vertex `a`, `(a, 1)` is the event type, and `(a, 2)` is the
present-day or removal mark. The children of vertex `a` are `2 * a + 1` and
`2 * a + 2`. Independence and uniformity of the coordinates are given by
`samplingNoiseLaw`, not by this type.
