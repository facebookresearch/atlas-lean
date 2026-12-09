# Models of (∞,1)-categories

All three presentations retain objects, directed arrows and the higher homotopies between arrows. They differ in where to look for a composite, a mapping space and the equivalences between objects.

- [Simplicial categories and coherent nerve presentations](simplicial-category-presentations.md) is a reading direction for the passage from simplicial mapping objects to a coherent nerve and the role of the model structures in making that comparison precise.
- [Segal and complete Segal-space presentations](complete-segal-presentations.md) is a reading direction for the Segal and completeness conditions and for comparing categorical equivalence with levelwise weak equivalence.

## Where composition lives

In a simplicial category $C$, composition and units are given by the enrichment. If every mapping simplicial set $C(x,y)$ is a [Kan complex](../../../Topology/homotopical-algebra/simplicial-methods/kan-complex.md), $C$ is *locally Kan*: the homs are spaces, but arrows between objects need not be invertible. An $m$-simplex of the coherent nerve is an enriched functor $\mathfrak C[\Delta^m]\to C$, where $\mathfrak C[\Delta^m]$ is the coherent realization of the standard simplex. A triangle specifies three arrows and a 1-simplex in $C(x,z)$ from the long edge to the enriched composite. The ordinary nerve of the category formed from the objects and just the 0-simplices of each hom would forget those paths.

In a [quasicategory](../quasicategories/README.md), a single simplicial set records all this data. An [inner horn](../quasicategories/quasi-category.md) given by two composable edges admits a triangle: the long edge is a choice of composite, not an operation specified in advance. Local Kan fibrancy is sufficient for the coherent nerve to be a quasicategory, not for the nerve itself to be Kan. The coherent realization–nerve adjunction is a Quillen equivalence between the Joyal and Bergner model structures; it compares the *derived* presentations, not their raw simplices. For the distinction between keeping only equivalences and inverting arrows, see the [worked example of the core and groupoid completion](../quasicategories/README.md#core-and-groupoid-completion).

In a Reedy-fibrant Segal space $W$, the objects, arrows and composable strings live in spaces $W_0,W_1,W_2,\ldots$. The mapping space between two specified objects is the fiber of the endpoint map $W_1\to W_0\times W_0$, which is a fibration. The Segal map in degree two identifies $W_2$ up to weak equivalence with the space of composable pairs, and the long-edge face records the composite. Rezk completeness is a separate test: the identity degeneracy from $W_0$ to the union of components of $W_1$ representing equivalences must be a weak equivalence. Then equivalence arrows with fixed endpoints are modeled by paths between those points in $W_0$. This does not force all arrows to be equivalences. To compare with the quasicategory model, take the vertices $(W_m)_0$ at every outer degree $m$ of a complete Segal space. This is the right adjoint in one Joyal–Tierney Quillen equivalence; it is not the diagonal of the bisimplicial set.

## Which weak equivalence

The Dwyer–Kan test for simplicial categories, and likewise for Segal spaces, asks for weak equivalences on mapping objects for all source pairs and essential surjectivity on the homotopy category. The mapping-object condition already accounts for full faithfulness on the homotopy category. For a map of Segal spaces, Dwyer–Kan equivalence is the weak equivalence test in Rezk's complete Segal-space model structure. A levelwise weak equivalence is sufficient; the converse holds when both spaces are complete. Without that hypothesis the [walking-isomorphism collapse](complete-segal-presentations.md#levelwise-and-localized-weak-equivalences) passes the Dwyer–Kan test but fails in degree zero. The objects can be equivalent without being the same point of the original object space.

For the general language of Quillen comparisons, see the [development of model categories](../../../Topology/homotopical-algebra/model-category-development/README.md). The [higher-dimensional Segal route](../../infinity-n-categories/segal-models/README.md) has a different scope: it allows additional dimensions of noninvertible morphisms.

## Sources

- [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT.pdf), Jacob Lurie, Section 1.1.5, Proposition 1.1.5.10 and Theorem 2.2.5.1, for the coherent nerve, its local Kan hypothesis and the Quillen equivalence.
- [*Elements of ∞-Category Theory*](https://emilyriehl.github.io/files/elements.pdf), Emily Riehl and Dominic Verity, Sections 1.1 and 12.1, for quasicategories and their cores, and Chapters 10–11 for change of model and model independence.
- [*A model category structure on the category of simplicial categories*](https://arxiv.org/abs/math/0406507), Julia E. Bergner, Section 1 and Theorem 1.1, for the simplicial-category model and its weak equivalences.
- [*A model for the homotopy theory of homotopy theory*](https://doi.org/10.1090/S0002-9947-00-02653-2), Charles Rezk, Sections 4–5, Proposition 6.4, Theorem 7.2, Proposition 7.6 and Theorem 7.7, for Segal spaces, completeness and the two weak-equivalence tests.
- [*Quasi-categories vs Segal spaces*](https://arxiv.org/pdf/math/0607820v2), André Joyal and Myles Tierney, Theorem 4.11, for the first-row comparison.
