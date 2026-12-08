# Lower tail of the best of `k` independent runs

Let `P` be a probability measure, `k ≥ 1`,
the edge weights nonnegative with total `W`, and `t ≥ 0`. Let `runs : Fin k → Ω → V → Bool` be
mutually independent measurable random assignments, each with expected cut weight `W / 2`. Then
the probability that every run cuts at most `W / 2 - t` is at most `exp (-2 k t² / W²)`.
Independence alone does not give the mean: independent constant runs cut nothing.
