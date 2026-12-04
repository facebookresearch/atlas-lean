# The diagonal fiber of a finite tower shift

For a finite inverse tower $A_0\leftarrow\cdots\leftarrow A_n$ of spectra, define $d:\prod_{j=0}^n A_j\to\prod_{j=0}^{n-1}A_j$ by $d_j(a)=a_j-r_j(a_{j+1})$. Its homotopy fiber is $A_n$, through the compatible diagonal whose entries are successive restrictions of $a_n$.

## Proof sketch

The map from A_n to the homotopy fiber is the tower cone. Use the triangular automorphism of the finite product that replaces each coordinate by its difference from the next restricted coordinate, leaving the final coordinate fixed. The difference map becomes the product projection, so its fiber is A_n.

## Depends on

- [The category of spectra](../../../spectra.md)
- [Limit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)

## Expansion

Provide the chosen stable spectral-model comparison for addition, finite products and derived fibers. Ordinary products and strict kernels alone do not construct this homotopy fiber.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked source](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Horizontal fiber calculation in the proof of Theorem II.4.10, p266; direct triangular-matrix derivation.
