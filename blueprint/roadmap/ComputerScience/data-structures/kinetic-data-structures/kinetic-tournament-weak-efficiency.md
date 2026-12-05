# A kinetic tournament is weakly efficient for affine motion

The kinetic tournament is weakly efficient for affine motion: for $n\geq 2$ the ratio of the worst-case number of processed certificate failures to the worst-case number of external events is $O(\log n)$. The maxima range over allowed motions separately; this does not bound the ratio on an individual motion. For $n=1$ there are no events and no ratio is needed.

**Derived finite bound.** Write $h=\lceil\log_2 n\rceil$. The failure bound is $nh$, and the largest number of root-winner changes is $n-1$. Since $n/(n-1)\leq 2$, the ratio of the two maxima is at most $2h$.

For comparison, the [sorted-list example](kinetic-data-structure-certificates-and-performance-criteria.md) can process $\binom n2$ swap events. A [kinetic heap-ordered tree](kinetic-heap-ordered-trees-process-at-most-the-transitive-closure-size-events.md) has a different event-count analysis, even though it also maintains the maximum.

## Depends on

- [Kinetic tournament for affine trajectories](kinetic-tournament.md)
- [Kinetic data structures: certificates, events and performance criteria](kinetic-data-structure-certificates-and-performance-criteria.md): weak efficiency and the distinction between external and internal events.

## Proof depends on

- [Total certificate failures in a kinetic tournament](kinetic-tournament-event-count.md)
- [A kinetic tournament can have exactly n − 1 root-winner changes](kinetic-tournament-root-winner-changes.md)

## Sources

- L. J. Guibas, "Kinetic data structures: a state of the art report", §§4–5, on efficiency and the tournament. <https://doi.org/10.1201/9781439863886-22>
