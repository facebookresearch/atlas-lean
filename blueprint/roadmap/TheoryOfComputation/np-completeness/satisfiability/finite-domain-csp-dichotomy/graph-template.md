# Graph targets as single-binary-relation templates

A target with `m` vertices and edge
list `F` is the template over the signature `[2]` whose single binary relation lists every
edge in both orientations, `[u, v]` and `[v, u]`. Fixing the target of the variable-target
GRAPH HOMOMORPHISM decision problem
`MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism.graphHomomorphismDec` to such a
template is graph `H`-colouring; `k`-colouring is the complete graph on `k` vertices read
this way. The binary relation is symmetric, as in `Cslib.Complexity.Karp.edgeGraph`.
