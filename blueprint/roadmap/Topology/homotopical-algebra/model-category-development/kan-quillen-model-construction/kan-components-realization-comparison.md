# Kan vertex components agree with realized path components

For a Kan complex X, the map sending a vertex to its realized path component induces a natural bijection π₀X→π₀|X|.

## Proof sketch

If X is empty then both component sets are empty. Otherwise the underlying n=0 homotopy set is the set of path components, independent of the chosen distinguished vertex. An edge realizes to a path, so the map is defined. Every point in the realization of a simplex is connected inside that simplex to a vertex, proving surjectivity. For each vertex equivalence class a, take the subsimplicial set X_a of simplices with a vertex in a. Every vertex of such a simplex is in the same class, since its edges connect them, so these are disjoint subsimplicial sets and X is their coproduct. Realization preserves that coproduct as a topological disjoint union; vertices in different classes cannot lie in one path component. This proves injectivity and naturality.

## Depends on

- [Vertex homotopy components of a Kan complex](kan-vertex-homotopy-components.md)
- [Geometric realization of a simplicial set](../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/geometric-realization.md)
- [Homotopy groups of a based space](../../../algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group.md)

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Lemma3.4.3, p85, complete coproduct-component proof read.
