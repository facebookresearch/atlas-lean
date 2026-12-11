# The max connected $k$-set log-rank problem as a decision problem

It accepts a bitstring
$x$ exactly when $x$ decodes, under the canonical bitstring encoding of instances
$(E, (c, R, k, (s, a, b)))$ (`ConnectedKSetInstance`), to a well-formed instance with a set $S$
of $k$ genes inducing a connected subgraph of the interaction graph and of score
$w(S) \ge (-1)^s a / b$; it rejects every bitstring that does not decode to an instance.

## Sources

- Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1, the max connected $k$-set log-rank problem.
