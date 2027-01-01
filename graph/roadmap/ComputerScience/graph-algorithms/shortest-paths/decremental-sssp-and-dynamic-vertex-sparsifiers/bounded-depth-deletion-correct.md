# Bounded-depth Even–Shiloach trees under edge deletion

A finite undirected unweighted
graph without self-loops admits the bounded BFS distance and parent invariant, and examining
a deleted edge's endpoints followed by neighbor notifications terminates and restores that
invariant. Levels never decrease, the root stays at zero, and infinity includes both unreachable
vertices and vertices past the cutoff, including when the cutoff is zero. If a nonroot's updated
level is finite, the examination selects a valid parent, possibly the same one as before.

At a reachable examination state, take a nonroot vertex with finite stored level $d$. Keep
neighbor levels fixed during the local scan. Start at $d$ with the pointer just past a prefix
of the adjacency list whose candidates have all been rejected at $d$: none has level plus one
equal to $d$. The pointer advances past failed candidates, increasing the trial level and
restarting when the list is exhausted. It stops at a neighbor one level below the trial level
or when the trial level exceeds the cutoff. A finished position is reachable, and every such
position reached from this start gives the same clipped minimum-based update. Each neighbor's
level plus one is at least $d$: this is an invariant of propagation, not an assumption of exact
distances. Adjacency enumeration supplies finiteness; symmetry makes edges undirected.

## Sources

- Even and Shiloach, "An On-Line Edge-Deletion Problem", J. ACM 28(1) (1981); Henzinger, Krinninger and Nanongkai, arXiv:1512.08148 and arXiv:1308.0776, §2.2; King, "Fully Dynamic Algorithms for Maintaining All-Pairs Shortest Paths and Transitive Closure in Digraphs", FOCS (1999).
