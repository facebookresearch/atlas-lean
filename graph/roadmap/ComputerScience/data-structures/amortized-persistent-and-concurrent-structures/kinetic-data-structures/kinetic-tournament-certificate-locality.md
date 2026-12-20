# Kinetic tournament certificates are compact and local

A kinetic tournament with $n$ leaves has exactly $n-1$ comparison certificates, including the comparisons with no scheduled failure. A given point takes part in at most one current certificate at each internal depth, so it takes part in at most $\lceil\log_2 n\rceil$ certificates.

A full binary tree with $n$ leaves has $n-1$ internal nodes: if it has $m$ internal nodes, counting its edges by children gives $2m=m+n-1$. A point can appear only in a comparison associated with an ancestor of its own leaf, and there is at most one such ancestor at each depth. After splitting a group of size $k$, the larger group has size at most $\lceil k/2\rceil$. Iterating, the groups at depth $d$ have size at most $\lceil n/2^d\rceil$, so every leaf is at depth at most $\lceil\log_2 n\rceil$.

## Depends on

- [Kinetic tournament for affine trajectories](kinetic-tournament.md)

## Sources

- L. J. Guibas, "Kinetic data structures: a state of the art report", §5, "An example KDS". <https://doi.org/10.1201/9781439863886-22>
