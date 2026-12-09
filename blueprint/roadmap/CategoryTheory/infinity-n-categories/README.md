# (∞,n)-categories

The integer $n$ is an invertibility cutoff, not a bound on cell dimension. Cells through dimension $n$ may be noninvertible; cells above $n$ are invertible up to coherent higher homotopy. In particular, there can still be nontrivial higher homotopies in arbitrarily large dimensions.

- [Complete n-fold Segal spaces](segal-models/README.md) gives a reading route into a presentation that keeps track of the different composition directions.

## Reading the cutoff in a hom-object

At $n=0$ all arrows and higher cells are invertible: this is the viewpoint of spaces, modeled in Topology by [Kan complexes](../../Topology/homotopical-algebra/simplicial-methods/kan-complex.md). At $n=1$, arrows can go one way, but morphisms between parallel arrows are invertible up to higher homotopy. The hom-objects of an [(∞,1)-category](../infinity-categories/README.md) are therefore mapping spaces. Fixing source and target objects shifts dimensions down by one. At $n=2$ a hom-object is itself an $(\infty,1)$-category: its objects are the original 1-morphisms and its arrows are the original 2-morphisms. Replacing that hom-category by its core would keep the 1-morphisms and their equivalences but discard the noninvertible 2-morphisms.

## A noninvertible two-cell

In the strict 2-category of categories, functors and natural transformations, let $F_i\colon [0]\to [2]$ select the object $i$ of the ordinal category $0\to 1\to 2$. The arrow $0\to 1$ gives a natural transformation $F_0\Rightarrow F_1$ with that single component. It has no inverse: there is no arrow $1\to 0$ in $[2]$. Stacking this transformation with the one from $F_1$ to $F_2$ gives the transformation with component $0\to 2$. This is vertical composition inside a single hom-category; whiskering by a functor out of $[2]$ instead applies that functor to the component. Taking only natural isomorphisms in the hom-category would discard the displayed 2-cell.

This example isolates the first two dimensions, with no nonidentity cells above dimension two. [Bicategories](../higher-categories/development-route/bicategories-and-two-cells.md) and [tricategories](../higher-categories/development-route/tricategories-gray-boundary.md) explain low-dimensional coherence; they are not a substitute for the generally nontrivial higher homotopy of an $(\infty,n)$-category.

## Sources

- [*Elements of ∞-Category Theory*](https://emilyriehl.github.io/files/elements.pdf), Emily Riehl and Dominic Verity, Appendix E.2–E.3, for the distinction between the one-arrow and higher-arrow settings.
- [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://doi.org/10.1016/j.aim.2016.11.014), Theo Johnson-Freyd and Claudia Scheimbauer, Appendix A, for multi-fold Segal presentations.
