# Kan vertex components agree with realized path components

For a Kan complex $X$, sending a vertex to its realized path component induces a natural bijection from `SSet.π₀ X` to the set of path components of $|X|$.

## Proof sketch

If X is empty then both component sets are empty. An edge realizes to a path, so the map is defined. Every point in the realization of a simplex is connected inside that simplex to a vertex, proving surjectivity. For each vertex equivalence class a, take the subsimplicial set X_a of simplices with a vertex in a. Every vertex of such a simplex is in the same class, since its edges connect them, so these are disjoint subsimplicial sets and X is their coproduct. Realization preserves that coproduct as a topological disjoint union; vertices in different classes cannot lie in one path component. This proves injectivity and naturality.

## Depends on

- [Kan complex](../../../simplicial-homotopy-theory/kan-quasi-category-foundations/kan-complex.md)
- [Connected components of a simplicial set](simplicial-connected-components.md)
- [Geometric realization of a simplicial set](../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/geometric-realization.md)
- [Path component of a point](../../../general-topology/path-component.md)

## Proof depends on

- [The single-edge relation in a Kan complex is an equivalence relation](kan-vertex-homotopy-components.md)

## Sources

- Mark Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Lemma 3.4.3, p. 85, for the comparison with the path components of geometric realization.
