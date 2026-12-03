# Limits from products and pullbacks

Let $\kappa$ be an infinite regular cardinal. An infinity-category with pullbacks and
$\kappa$-small products has all $\kappa$-small limits. A functor preserving those
products and pullbacks preserves those limits. The indexing simplicial sets and the
product sets have fewer than $\kappa$ nondegenerate simplices and elements, respectively.

## Proof sketch

Dualize the source cell construction for colimits. For $\kappa=\omega$ the finite
cell construction suffices. For $\kappa>\omega$, first construct the limit for each
finite-dimensional skeleton by simplex attachment and products/pullbacks. The full
shape is the union of its skeleta. Its sequential limit reduces to a one-dimensional
shape with countably many vertices and successive edges, which is $\kappa$-small.
The same universal-property construction gives the preservation statement.

## Depends on

- [Limits in infinity-categories](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [Infinity-categories of cones and cocones](../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/cone-infinity-category.md)

## Proof depends on

- [Pointwise functor limits and colimits](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009, corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), the duals of Propositions 4.4.2.6–4.4.2.7, pp. 296–297; Corollaries 4.4.2.4 and 4.2.3.10 for the finite and skeletal steps.

## Expansion

1. Supply the finite cell-attachment/gluing theorem for indexing simplicial sets, dual to HTT Proposition 4.4.2.2 and its finite-colimit consequences.
2. Supply the skeletal-union comparison of Corollary 4.2.3.10 and the cofinal successive-edge model for a countable sequence.
3. Assemble these source constructions without enlarging the stated indexing size, and prove their functor-preservation version.

These indexing-shape and sequential-limit constructions remain proof prerequisites.
