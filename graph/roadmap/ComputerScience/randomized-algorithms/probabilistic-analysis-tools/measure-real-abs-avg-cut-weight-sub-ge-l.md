# Two-sided tail of the average of `k` independent runs

Let `P` be a probability measure,
`k ≥ 1`, the edge weights nonnegative with total `W`, and `t ≥ 0`. Let
`runs : Fin k → Ω → V → Bool` be mutually independent measurable random assignments, each with
expected cut weight `W / 2`. Then `P(|average cut weight of the runs - W / 2| ≥ t)` is at most
`2 exp (-2 k t² / W²)`.
