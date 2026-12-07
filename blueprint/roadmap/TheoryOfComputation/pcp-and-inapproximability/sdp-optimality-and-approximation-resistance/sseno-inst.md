# NO instances of small-set expansion

An instance `(n, E)`, a vertex count `n` with a list
`E` of pairs of natural numbers, is a NO instance when `n ≥ 1`, its graph
`Cslib.Complexity.Karp.edgeGraph n E` (the pairs read in either orientation as the edges of a simple
graph on `{0, …, n - 1}`, with loops and pairs having an endpoint at least `n` discarded) is
`d`-regular for some `d ≥ 1`, and every nonempty vertex subset `S` of measure `|S| / n = δ` has edge
expansion `Φ(S)` at least `1 - η`. Here `η` and `δ` are any reals; when no nonempty subset has
measure `δ` (for instance when `δ = 0`), the last condition holds vacuously. Raghavendra and Steurer
(Problem 1) and Raghavendra, Steurer and Tulsiani (Problem 5.3) state this case for a regular graph
and positive constants `η` and `δ`, with sets of measure exactly `δ`.

## Remarks

Raghavendra and Steurer (Section 1, Problem 1 and Conjecture 1.3) state Gap-Small-Set Expansion $(\eta, \delta)$ for "a graph $G$ and constants $\eta, \delta > 0$", restricting attention to regular graphs, with $\Phi_G(\delta) = \min_{\mu(S) = \delta} \Phi(S)$ and $\mu(S) = |S|/n$. Raghavendra, Steurer and Tulsiani (Section 1 and Problem 5.3) state Small-Set Expansion $(\eta, \delta)$ for "a regular graph $G = (V, E)$", and give the NO case as "No: All sets $S \subseteq V$ with $\mu(S) = \delta$ are highly expanding having $\Phi_G(S) \ge 1 - \eta$." This definition extends the source case to all real $\eta$ and $\delta$ and to raw inputs: the input is a vertex count $n$ with a list of pairs of natural numbers, read as a simple undirected graph on $\{0, \dots, n - 1\}$ with loops and pairs having an endpoint at least $n$ discarded, and the set $S$ is nonempty. At $\delta = 0$ the NO condition holds for every admissible graph, as no nonempty set has measure $0$.

## Sources

- P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture", STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion problems", CCC (2012).
