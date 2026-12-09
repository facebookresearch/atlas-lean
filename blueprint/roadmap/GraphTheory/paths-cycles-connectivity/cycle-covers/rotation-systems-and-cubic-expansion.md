# Rotation systems and cubic expansion of a loopless multigraph

Let $G$ be a finite loopless multigraph. Each edge has two numbered ends, which are distinct **half-edges** even before their incident vertices are specified. The half-edges incident with a vertex form its fiber. A **rotation system** $R$ is a fixed-point-free permutation of all half-edges that preserves each vertex fiber and restricts to one cycle on each nonempty fiber.

The **cubic expansion** of $(G,R)$ has one vertex for each original half-edge. Its edge set is the disjoint union of two sets:

- one spoke for each original edge, joining the vertices corresponding to its two ends;
- one ring edge indexed by each half-edge $h$, joining $h$ to $R(h)$.

In particular, a two-element fiber gives two different parallel ring edges, indexed by its two half-edges. An isolated vertex of $G$ contributes no vertex to the expansion.

## Depends on

- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md): the underlying multigraph model with distinct edge objects.

## Expansion

State, with a settling source, that every finite loopless bridgeless multigraph has a rotation system, and that for every rotation system the cubic expansion is loopless, has every vertex of degree three, and is bridgeless whenever the multigraph is.

## Sources

- E. Eiben, R. Jajcay and P. Šparl, “Symmetry properties of generalized graph truncations”, *J. Combin. Theory Ser. B* 137 (2019), 291–315, <https://doi.org/10.1016/j.jctb.2019.01.002>; author copy [arXiv:1704.07165v1](https://arxiv.org/abs/1704.07165v1), §2: the generalized truncation, a related construction for regular graphs.
