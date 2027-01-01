# The two-leaf obstruction to tail moves

On a fixed set of two distinct leaf labels, tier one has exactly two binary networks up to label-preserving isomorphism. They are distinguished by which label is the child of the reticulation. A single head move exchanges the two classes, but no finite sequence of tail moves joins them.

## Depends on

- [Relocating one end of a network arc](relocating-one-end-of-a-network-arc.md)

## Proof depends on

- The sums of indegrees and outdegrees in a finite directed graph both count the arcs.
- Every vertex of a finite acyclic directed graph with unique source is reachable from that source, by tracing incoming arcs backwards.
- A property unchanged by each step of a finite sequence is unchanged between its endpoints.

## Expansion

Check the two-leaf exception against the source. Count the splits and determine the two parents of the reticulation. A subdivision of its outgoing arc would make its child a split in the result of a tail move.

## Sources

- Remie Janssen, *Heading in the right direction? Using head moves to traverse phylogenetic network space*, DOI 10.7155/jgaa.00559, for the exception to head-move simulation. The classification and distinguishing label follow from the degree constraints.
