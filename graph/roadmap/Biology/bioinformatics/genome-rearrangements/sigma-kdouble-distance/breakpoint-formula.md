# Breakpoint double distance

Suppose the singular and duplicated genomes in `i` are
well formed (`WellFormed .unrestricted i`), with no restriction on chromosome layout.
The family count $n$ is encoded by $n$ true bits, and each adjacency list describes a
matching with distinct, in-range edges written smaller endpoint first.

At cutoff $k = 2$, some resolution attains `twiceBreakpointFormula i` and none costs less.
This value is already twice the minimum distance: $4n - 2a - t$. After forgetting copy labels,
$a$ counts duplicated adjacencies that occur in the singular genome (at most two per singular
adjacency), and $t$ counts duplicated telomeres that remain telomeres in the singular genome.

## Sources

- Cunha et al., arXiv:2411.01691, Section 2.2 (breakpoint double distance).
