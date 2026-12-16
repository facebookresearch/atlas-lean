# Has Finite Moment

`η.HasFiniteMoment q` holds exactly when $1 \le q < \infty$ and, for every state $s$ and action
$a$, the absolute moment $\int |x|^q\,\eta(s,a)(dx)$ is finite. For an admissible $q$, this
finiteness is expressed by `MemLp id q (η s a : Measure ℝ)`, with real exponent `q.toReal` in the
integral. The predicate is false for $q < 1$ or $q = \infty$, even for bounded laws.
