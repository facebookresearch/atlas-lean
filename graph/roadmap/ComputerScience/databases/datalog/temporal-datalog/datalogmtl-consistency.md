# Consistency of a datalogMTL program and a data instance

Let $\Pi$ be a [datalogMTL program, with or without diamonds in rule heads](datalogmtl-diamond-head-programs.md). A data instance $\mathcal D$ is a finite set of facts $P(\vec c)@\iota$, with $P(\vec c)$ a ground predicate atom on a tuple of individual constants and $\iota$ an [interval](datalogmtl-intervals-and-ranges.md). The fact requires $P(\vec c)$ to hold at every time in $\iota$.

An interpretation is a *model* of $(\Pi,\mathcal D)$ if it satisfies every fact of $\mathcal D$ and, for every assignment of individuals to variables, every real time $t$, and every rule of $\Pi$, it makes the head true at $t$ whenever it makes every body conjunct true there. Truth is that of the [metric atoms](datalogmtl-metric-atoms.md) and the [rule language](datalogmtl-diamond-head-programs.md). The pair is *consistent* if it has a model. Consistency checking asks, given both $\Pi$ and $\mathcal D$, whether such a model exists.

## Depends on

- [Intervals and ranges in datalogMTL](datalogmtl-intervals-and-ranges.md)
- [Metric atoms and interpretations](datalogmtl-metric-atoms.md)
- [DatalogMTL programs with diamonds in rule heads](datalogmtl-diamond-head-programs.md)

## Proof depends on

None (definition).

## Sources

- S. Brandt, E. Güzel Kalaycı, V. Ryzhikov, G. Xiao and M. Zakharyaschev, [“Querying Log Data with Metric Temporal Logic”](https://doi.org/10.1613/jair.1.11229), *Journal of Artificial Intelligence Research* 62 (2018), §2, pp. 834–835 (data instances, interpretations, models and consistency); §3, Theorem 10, p. 846 (diamond-head programs).
