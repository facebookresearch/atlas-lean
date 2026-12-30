# Stationary divisor methods

For each $\delta \in [0, 1]$ the $\delta$-divisor method apportions seats by scaling populations with a common multiplier and rounding up when the fractional part exceeds $\delta$, down when it is below $\delta$, and either way when it equals $\delta$; an apportionment produced by two of these methods is produced by every method in between, and the number of values of $\delta$ in $(0, 1)$ where the output changes is at most the number of vertices of a level in an arrangement of at most $2n - 1$ lines, $n$ being the number of states.

## Idea

Jefferson ($\delta = 1$), Webster ($\delta = 1/2$) and Adams ($\delta = 0$) are three members of one family. Cembrano, Correa, Schmidt-Kraepelin, Tsigonias-Dimitriadis and Verdugo study how the output changes as $\delta$ moves through $[0, 1]$: the set of $\delta$ producing a given apportionment is an interval, because multipliers that work at two values of $\delta$ can be interpolated linearly. The values of $\delta$ where the output changes are the *breaking points*. Seat $t + 1$ of state $i$ is awarded when the multiplier reaches the seat line $(t + \delta)/p_i$, so the output at $\delta$ is read off the $H$-th lowest seat line; a breaking point is a point where two seat lines meet on it, and only $2n - 1$ seat lines ever meet it. The resulting numerical bounds (Corollary 1) and the matching lower bound are not stated here. Each $\delta$-divisor method is the divisor method with signpost sequence $s(t) = t - 1 + \delta$, so under the house size assumption ($H \ge n$ when $\delta = 0$) the optimization view of [Divisor apportionments are the optimal seat vectors](../divisor-methods-as-optimization/divisor-apportionment-optimality.md) applies to it.

## Statements

- [Outputs of stationary divisor methods form intervals in δ](stationary-divisor-outputs-are-intervals-in-delta.md)
- [Breaking points are bounded by a level of at most 2n − 1 lines](breaking-points-are-bounded-by-a-level-of-few-lines.md)
- [Breaking points are vertices of the threshold](breaking-points-are-vertices-of-the-threshold.md)
- [Seat-line characterization of the outputs of a stationary divisor method](seat-line-characterization-of-delta-divisor-outputs.md)
- [Apportionment instance](apportionment-instance.md)
- [δ-rounding](delta-rounding.md)
- [δ-divisor method](delta-divisor-method.md)
- [Breaking points](breaking-points.md)
- [Stationary divisor methods are divisor methods](stationary-divisor-methods-as-signpost-methods.md)
- [Seat lines and the threshold of an apportionment instance](seat-lines-and-the-threshold-of-an-apportionment-instance.md): the geometric model

## Sources

- J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, "New Combinatorial Insights for Monotone Apportionment", *Mathematics of Operations Research*, published online 14 October 2025 (Articles in Advance), <https://doi.org/10.1287/moor.2024.0817>; published version, on J. Correa's page: <http://dii.uchile.cl/~jcorrea/papers/Journals/2025CCSTV.pdf>.
