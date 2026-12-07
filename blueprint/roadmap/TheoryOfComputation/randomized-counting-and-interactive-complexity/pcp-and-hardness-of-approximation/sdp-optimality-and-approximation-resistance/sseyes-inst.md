# YES instances of small-set expansion

An instance `(n, E)`, a vertex count `n` with a list
`E` of pairs of natural numbers, is a YES instance when `n ≥ 1`, its graph
`Cslib.Complexity.Karp.edgeGraph n E` (the pairs read in either orientation as the edges of a simple
graph on `{0, …, n - 1}`, with loops and pairs having an endpoint at least `n` discarded) is
`d`-regular for some `d ≥ 1`, and some nonempty vertex subset `S` of measure `|S| / n = δ` has edge
expansion `Φ(S)` at most `η`, where `Φ` is
`MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann.Φ`. Here `η` and `δ` are
any reals, so at `δ = 0` no instance is a YES instance. Raghavendra and Steurer (Problem 1) and
Raghavendra, Steurer and Tulsiani (Problem 5.3) state this case for a regular graph and positive
constants `η` and `δ`, with a set of measure exactly `δ`.

## Remarks

Raghavendra and Steurer (Section 1, Problem 1 and Conjecture 1.3) state Gap-Small-Set Expansion $(\eta, \delta)$ for "a graph $G$ and constants $\eta, \delta > 0$", restricting attention to regular graphs, with $\Phi_G(\delta) = \min_{\mu(S) = \delta} \Phi(S)$ and $\mu(S) = |S|/n$. Raghavendra, Steurer and Tulsiani (Section 1 and Problem 5.3) state Small-Set Expansion $(\eta, \delta)$ for "a regular graph $G = (V, E)$", and give the YES case as "Yes: There exists a non-expanding set $S \subseteq V$ with $\mu(S) = \delta$ and $\Phi_G(S) \le \eta$." This definition extends the source case to all real $\eta$ and $\delta$ and to raw inputs: the input is a vertex count $n$ with a list of pairs of natural numbers, read as a simple undirected graph on $\{0, \dots, n - 1\}$ with loops and pairs having an endpoint at least $n$ discarded, and the set $S$ is nonempty. At $\delta = 0$ no nonempty set is a YES witness.

## Sources

- P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture", STOC (2010); P. Raghavendra, D. Steurer and M. Tulsiani, "Reductions between expansion problems", CCC (2012).
