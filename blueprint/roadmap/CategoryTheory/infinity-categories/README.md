# (∞,1)-categories

An $(\infty,1)$-category retains higher homotopies between arrows instead of passing directly to homotopy classes. The arrows need not be invertible, but cells above dimension one are invertible up to coherent higher homotopy. Between objects $x$ and $y$ there is a *mapping space*, whose connected components give the set of arrows $x\to y$ in the homotopy category. For an ordinary category regarded through its nerve, these mapping spaces are discrete up to equivalence.

## Reading order

Start with the [quasicategory guide](quasicategories/README.md): ordinary nerves explain why an inner horn models composition, and the walking arrow $0\to 1$ shows why categorical equivalence differs from weak homotopy equivalence of the underlying simplicial sets. Then read [core and groupoid completion](quasicategories/README.md#core-and-groupoid-completion) to see two distinct ways an $(\infty,1)$-category gives a space.

Continue to [models of $(\infty,1)$-categories](models/README.md). Compare how each presentation stores composition: as enrichment in simplicial sets, as horn fillers, or as the Segal description of composable strings. The comparison is at the level of the theories presented; the objects and weak equivalences in the underlying model categories need not be the same.

One use of higher mapping spaces is [localization](../localization-of-categories/README.md). Starting with a category and specified weak equivalences, simplicial localization inverts those maps while retaining homotopy information in the mapping objects. This is more than forming the ordinary category of fractions. For the space-side use of these tools, compare [geometric realization and Kan complexes](../../Topology/homotopical-algebra/simplicial-methods/README.md). For dimensions in which 2-morphisms or higher morphisms can also be noninvertible, see [(∞,n)-categories](../infinity-n-categories/README.md).

## Contents

- [Quasicategories](quasicategories/README.md)
- [Models of (∞,1)-categories](models/README.md)

## Sources

Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT.pdf), §§1.1–1.2, for the simplicial-set approach and the passage from higher morphisms to homotopy categories.

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory*](https://elements-book.github.io/elements.pdf), §1.1 for quasicategories and Chapters 10–11 for categorical constructions that are independent of the chosen presentation.

William G. Dwyer and Daniel M. Kan, *Simplicial localizations of categories*, *Journal of Pure and Applied Algebra* 17 (1980), 267–284, for the construction of simplicial mapping objects in a localization.
