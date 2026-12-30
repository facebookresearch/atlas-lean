# The biconnected components partition the edges

Let $G=(V,E)$ be a finite simple undirected graph, possibly disconnected. The
[biconnected components](biconnected-edge-classes.md) form a partition of $E$.
For edges $e,f \in E$, the equality $B(e)=B(f)$ holds if and only if $e=f$ or
some cycle of $G$ contains both $e$ and $f$.

The singleton parts are exactly the sets $\{e\}$ for which $e$ is a
[bridge](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-not-reachable.md).
When $E$ is empty the partition is empty.

## Depends on

- [Biconnected components as classes of edges](biconnected-edge-classes.md)
- [An edge is a cut edge iff deleting it separates its ends](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-not-reachable.md)

## Proof depends on

For the singleton criterion, an edge of a simple graph is a bridge exactly when no cycle
contains it. This is the Mathlib lemma `SimpleGraph.isBridge_iff_forall_cycle_notMem`.

## Sources

See [the reference to Tarjan, §3, Lemma 3, p. 150](README.md#sources) (not read; unverified)
and [the edge and vertex conventions](README.md#edge-and-vertex-conventions).
