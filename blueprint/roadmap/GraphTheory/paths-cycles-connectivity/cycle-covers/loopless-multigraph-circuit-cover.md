# Circuits and double covers of finite loopless multigraphs

A finite loopless multigraph has a finite vertex set and a separate finite set of edge objects, each with two distinct endpoints. Parallel edges remain distinct. A cut consists of all edge objects with exactly one endpoint in a given vertex subset; bridgeless means no such cut has cardinality one.

An even edge set has even degree at every vertex, counting edge ends. A circuit is a nonempty inclusion-minimal even edge set. In particular two distinct parallel edges form a circuit. A cycle double cover is a finite list of circuits in which every edge object belongs to exactly two list entries; two entries may be the same circuit. For an edgeless graph the empty list is allowed.

## Expansion

Use a finite multigraph model with separately indexed edges, not a simple-graph adjacency relation that merges parallel edges. Prove that the singleton-cut test matches deletion of a bridge and that minimal nonempty even edge sets agree with simple closed walks up to their edge sets, including digons and disconnected graphs.

## Sources

- G. Szekeres, "Polyhedral decompositions of cubic graphs", Bull. Austral. Math. Soc. 8 (1973), no. 3, 367–387, <https://doi.org/10.1017/S0004972700042660>, p. 372: families of circuits in which every edge occurs exactly twice.
- S. Oum, "A proof of the cycle double cover conjecture by OpenAI: An exposition", arXiv:2607.16356v3 (2026), preprint, §1, <https://arxiv.org/abs/2607.16356>: bridges, cycles, and a cycle double cover as a list of cycles such that every edge is in exactly two of them.
