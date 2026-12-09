# Rotation systems and cubic expansion of a loopless multigraph

Let $G$ be a finite loopless multigraph. Each edge has two numbered ends, which are distinct **half-edges** even before their incident vertices are specified. The half-edges incident with a vertex form its fiber. A **rotation system** $R$ is a fixed-point-free permutation of all half-edges that preserves each vertex fiber and restricts to one cycle on each nonempty fiber.

The **cubic expansion** of $(G,R)$ has one vertex for each original half-edge. Its edge set is the disjoint union of two sets:

- one spoke for each original edge, joining the vertices corresponding to its two ends;
- one ring edge indexed by each half-edge $h$, joining $h$ to $R(h)$.

In particular, a two-element fiber gives two different parallel ring edges, indexed by its two half-edges. An isolated vertex of $G$ contributes no vertex to the expansion.

## Depends on

- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md): the underlying multigraph model with distinct edge objects.

## Sources

- [CDCLean, `Expansion.lean` at `577e9d9`](https://github.com/openai/cdc-lean/blob/577e9d9ea326d520f80672ee69b830bf1d513df5/CDCLean/Expansion.lean#L19-L27) (rotation systems) and [the expansion construction](https://github.com/openai/cdc-lean/blob/577e9d9ea326d520f80672ee69b830bf1d513df5/CDCLean/Expansion.lean#L197-L263) (half-edge vertices and separately indexed spokes and rings).
