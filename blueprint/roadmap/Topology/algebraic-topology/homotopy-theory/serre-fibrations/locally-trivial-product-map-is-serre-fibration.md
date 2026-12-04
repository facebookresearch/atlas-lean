# Locally trivial product maps are Serre fibrations

Let p:E→B be continuous. Suppose B has an open cover $\{U_a\}$ and homeomorphisms p^−1(U_a)≅U_a×F_a commuting with the projection to U_a. Then p is a Serre fibration. The same construction extends a prescribed compatible lift on $C_n×\{0\}∪∂C_n×[0,1]$ for every n≥0. The fibres F_a may vary between components and may be empty.

## Proof sketch

Prove the relative cubical extension statement by induction on dimension. The inverse images of the trivializing neighborhoods cover the compact cube cylinder under a given base homotopy. A Lebesgue number yields a finite grid of spatial cubes and time intervals such that every closed product block maps into one U_a. Construct compatible lifts on the grid skeleton in increasing dimension, retaining any prescribed outer-boundary lift and the initial lift. For a lower-dimensional face use the inductive relative statement; for each top-dimensional spatial cube proceed through the time intervals in order. On one product block the bottom lift and side lifts already exist. In its product chart, their second coordinate is a continuous map from the bottom-and-sides subset to F_a. Compose it with the preceding retraction to extend this coordinate over the block; its first coordinate is the given base homotopy. Undo the product chart. The new lift agrees on every prescribed face, so finite closed gluing gives a continuous lift over the whole cylinder. With no prescribed outer-boundary lift, first construct its grid faces by the same lower-dimensional induction. This proves the disk/cube lifting property, including n=0 path lifting. The argument uses only local charts, so it also covers varying or empty fibres; an incompatible empty-fibre block cannot occur when a bottom lift is given.

## Depends on

- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Serre fibrations](../serre-fibration.md)

## Proof depends on

- [A cube cylinder retracts onto its bottom and boundary sides](cube-boundary-cylinder-retraction.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Proposition4.48 and its complete finite-grid/cube proof, pp379–380; only its local product charts, compact grid subdivision and retraction construction are used.
