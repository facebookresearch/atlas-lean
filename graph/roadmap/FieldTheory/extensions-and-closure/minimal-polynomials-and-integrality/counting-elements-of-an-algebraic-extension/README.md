# Counting elements of an algebraic extension

Let $R$ and $L$ be commutative integral domains, with $L$ a unital $R$-algebra that is torsion-free as an $R$-module (multiplication by a nonzero scalar is injective). If every element of $L$ is a root of some nonzero polynomial over $R$, then the number of elements of $L$ is at most $\max\{|R|,\aleph_0\}$, both cardinalities being read in a common universe.

## Idea

An element can be recorded together with a nonzero polynomial that vanishes at it. Counting the polynomials and then the finitely many roots of each bounds the number of elements. This question differs from finding a minimal polynomial, measuring a vector-space degree, or counting embeddings of a simple extension. For fields, the hypothesis is that of an [algebraic extension](https://github.com/facebookresearch/atlas-lean/blob/33900095615ee78442919b7774dc3a915ca5a72c/graph/roadmap/FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-extension.md); the bound concerns elements, not the [degree of the extension](https://github.com/facebookresearch/atlas-lean/blob/33900095615ee78442919b7774dc3a915ca5a72c/graph/roadmap/FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md).

## Statements

- [The cardinality bound for an algebraic extension of domains](bound-by-the-cardinality-of-the-base.md)
- [Counting elements by pairs of polynomials and roots](counting-polynomial-root-pairs.md): the count the bound comes from.

## Sources

- The Stacks Project, [Lemma 9.8.9 (Tag 09GK)](https://stacks.math.columbia.edu/tag/09GK), statement revision `611da6686f6e84cb98fe2176cba2d33e8c702d0f`, for the counting argument in the field-extension case. The articles state separately the hypotheses for the corresponding domain results.
