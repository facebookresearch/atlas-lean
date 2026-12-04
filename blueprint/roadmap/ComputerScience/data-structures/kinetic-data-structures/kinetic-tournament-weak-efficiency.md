# A kinetic tournament is weakly efficient for affine motion

For $n\geq 2$ affine trajectories as in a kinetic tournament, the worst-case number of processed certificate failures is at most $2\lceil\log_2 n\rceil$ times the worst-case number of external events, where the two maxima range over allowed motions separately. Indeed, the failure bound is $n\lceil\log_2 n\rceil$, the largest number of external events is $n-1$, and $n/(n-1)\leq 2$. Thus the tournament is weakly efficient. This does not give the same bound on each individual motion: for $n\geq 3$, some motions have internal events and no change of the root winner. For $n=2$ the only comparison is at the root, so every failure changes the root winner. For $n=1$ there are no events and no ratio is needed.

For comparison, the [sorted-list example](kinetic-data-structure-certificates-and-performance-criteria.md) can process $\binom n2$ swap events. A [kinetic heap-ordered tree](kinetic-heap-ordered-trees-process-at-most-the-transitive-closure-size-events.md) has a different event-count analysis, even though it also maintains the maximum.

## Depends on

- [Kinetic tournament for affine trajectories](kinetic-tournament.md)
- [Kinetic data structures: certificates, events and performance criteria](kinetic-data-structure-certificates-and-performance-criteria.md): weak efficiency and the distinction between external and internal events.

## Proof depends on

- [Total certificate failures in a kinetic tournament](kinetic-tournament-event-count.md)
- [A kinetic tournament can have exactly n − 1 root-winner changes](kinetic-tournament-root-winner-changes.md)

## Sources

- L. J. Guibas, "Kinetic data structures: a state of the art report", §§4–5, on efficiency and the tournament. <https://doi.org/10.1201/9781439863886-22>
