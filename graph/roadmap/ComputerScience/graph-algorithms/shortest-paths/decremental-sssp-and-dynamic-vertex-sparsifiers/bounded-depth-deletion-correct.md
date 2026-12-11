# Bounded-depth Even–Shiloach trees under edge deletion

A finite undirected unweighted
graph without self-loops admits the bounded BFS distance and parent invariant, and examining
a deleted edge's endpoints followed by neighbor notifications terminates and restores that
invariant. Levels
never decrease, the root stays at zero, and infinity includes both unreachable vertices and
vertices past the cutoff, including when the cutoff is zero. Each finite nonroot examination
replaces its parent even when its level does not change.

The heap-free refinement holds at each reachable examination state: with neighboring levels
fixed during that local scan, a pointer past already rejected candidates advances until it
finds a preceding-level neighbor, or increments the level and restarts. Every completed scan
gives the same clipped minimum-based update. Neighboring candidates are at least the stored
finite level; the conclusion supplies this invariant rather than assuming exact distances
during propagation. Adjacency enumeration supplies finiteness; symmetry makes edges undirected.

## Sources

- Even and Shiloach, "An On-Line Edge-Deletion Problem", J. ACM 28(1) (1981); Henzinger, Krinninger and Nanongkai, arXiv:1512.08148 and arXiv:1308.0776, §2.2; King, "Fully Dynamic Algorithms for Maintaining All-Pairs Shortest Paths and Transitive Closure in Digraphs", FOCS (1999).
