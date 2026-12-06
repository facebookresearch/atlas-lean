# The single-edge relation in a Kan complex is an equivalence relation

For a Kan complex $X$, the relation `SSet.π₀Rel` on its vertices, which holds when there is an edge from the first vertex to the second, is an equivalence relation. Thus `SSet.π₀ X` is the quotient by that single-edge relation, without taking a larger equivalence closure.

## Proof sketch

Reflexivity uses s₀x. For symmetry fill Λ₀[2] with the edge x→y and the degenerate edge x→x; the missing face is an edge y→x. For transitivity fill Λ₁[2] on composable edges x→y and y→z; the missing face is x→z. Thus the quotient is defined without a model-category axiom.

## Depends on

- [Kan complex](../../../simplicial-homotopy-theory/kan-quasi-category-foundations/kan-complex.md)
- [Connected components of a simplicial set](simplicial-connected-components.md)
- [Boundary and horn generators of the Kan–Quillen model](boundary-and-horn-model-generators.md)

## Sources

- Mark Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Definition 3.4.1 and Lemma 3.4.2, pp. 84–85, for the single-edge relation and its Kan equivalence-relation proof.
