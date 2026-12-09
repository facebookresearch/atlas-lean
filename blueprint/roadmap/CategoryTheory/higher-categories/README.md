# Bicategories and higher categories

A bicategory has 2-cells between parallel arrows, and its composition is associative and unital up to specified coherent isomorphisms. The [graduate reading guide](curriculum/README.md) starts with bicategories and 2-categories, then leads through lax, oplax and pseudofunctors, transformations and modifications, adjunctions, mates, Kan extensions, spans, and the bicategorical Yoneda embedding.

## Which dimension?

Start with the [finite-dimensional route](development-route/README.md) for bicategories, tricategories, and their explicit coherence data. A bicategory can have noninvertible 2-cells, regardless of whether its composition is strict. This is different from an [(∞,1)-category](../infinity-categories/README.md), where 2-cells and all higher cells are invertible up to coherent homotopy, while arrows need not be.

Follow [(∞,n)-categories](../infinity-n-categories/README.md) for higher homotopy with noninvertible cells allowed through dimension $n$. At $n=2$ the objects, arrows, and 2-cells of a bicategory give useful examples, but finite-dimensional coherence does not account for all the higher homotopy in a general $(\infty,2)$-category. Read the comparison of [multi-fold Segal presentations](../infinity-n-categories/segal-models/README.md) for how the different composition directions enter one such model.

## Where Topology enters

A [simplicial set](../../Topology/homotopical-algebra/simplicial-methods/README.md) can be used either to present a space or to present a category with higher homotopies. For the categorical use, start with [Quasicategories](../infinity-categories/quasicategories/README.md), then compare with simplicial enrichment and complete Segal spaces. For general lifting and factorization methods used in those comparisons, see [Homotopy Theory](../../Topology/homotopical-algebra/README.md).

## Contents

- [Bicategories, 2-categories and an entry to ∞-categories: a graduate reading guide](curriculum/README.md)
- [Higher-category development route](development-route/README.md)

## Sources

Jean Bénabou, [*Introduction to bicategories*](https://doi.org/10.1007/BFb0074299), 1967, for bicategorical composition and coherence. Tom Leinster, [*Basic Bicategories*](https://arxiv.org/abs/math/9810017), for bicategories, homomorphisms, transformations, and modifications.

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory*](https://elements-book.github.io/elements.pdf), for the $(\infty,1)$-categorical route. See each model guide for sources that compare different presentations.
