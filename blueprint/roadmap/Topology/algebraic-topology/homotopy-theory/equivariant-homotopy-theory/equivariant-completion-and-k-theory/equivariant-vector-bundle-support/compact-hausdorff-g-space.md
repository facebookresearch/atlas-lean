# Compact Hausdorff G-spaces

For a compact Lie group G, a compact Hausdorff G-space is a compact Hausdorff topological space X with an action satisfying 1x=x and g(hx)=(gh)x, whose map G×X→X is jointly continuous. A G-map is a continuous equivariant map. No condition that G act trivially is imposed.

## Construction

Reuse MulAction and ContinuousSMul, with CompactSpace and T2Space on X. This is a specialization of the native action classes, rather than a parallel action structure. It differs from the finite/discrete-group convention used by the genuine finite-G spectrum pages.

## Depends on

- [Lie group](../../../../../../Geometry/differential-topology/lie-group.md)
- [Topological group](../../../../../topological-groups/topological-group.md)

## Sources

- Graeme Segal, Equivariant K-theory, Publications mathematiques de l'IHES 34 (1968), 129–151 — [source edition](https://www.numdam.org/item/PMIHES_1968__34__129_0.pdf), §1 opening definitions, printed p129.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/MulAction.lean), ContinuousSMul, lines40–48; jointly continuous scalar-action map.
