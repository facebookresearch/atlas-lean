# The diagonal fiber of a finite tower shift

For a finite inverse tower $A_0\leftarrow\cdots\leftarrow A_n$ of spectra, define $d:\prod_{j=0}^n A_j\to\prod_{j=0}^{n-1}A_j$ by $d_j(a)=a_j-r_j(a_{j+1})$. Its homotopy fiber is $A_n$, through the compatible diagonal whose entries are successive restrictions of $a_n$.

## Proof sketch

The map from A_n to the homotopy fiber is the tower cone. Use the triangular automorphism of the finite product that replaces each coordinate by its difference from the next restricted coordinate, leaving the final coordinate fixed. The difference map becomes the product projection, so its fiber is A_n.

## Depends on

- [The category of spectra](../../../spectra.md)
- [Limit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [A spectral homotopy equalizer is a difference-map fiber](spectral-equalizer-difference-fiber.md)

## Expansion

Construct the natural comparison with the limit cone of the finite inverse tower, using its difference map in the stable category of spectra. Check the components on all fibers, including the empty target product when $n=0$.

## Sources

- Douglas C. Ravenel, *Nilpotence and Periodicity in Stable Homotopy Theory*, Princeton University Press, 1992 — [book](https://doi.org/10.1515/9781400882489), Definition A.5.14 and the preceding shift-map formula, §A.5.
- Jacob Lurie, *Higher Algebra*, September 2017 — [text](https://www.math.ias.edu/~lurie/papers/HA.pdf), Remark 1.1.3.5.
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), proof of Theorem II.4.10, p. 266.
