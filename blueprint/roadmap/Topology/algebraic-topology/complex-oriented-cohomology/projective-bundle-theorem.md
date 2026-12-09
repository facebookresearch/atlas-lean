# Projective bundle theorem

Let $V\to X$ be a rank $r>0$ complex vector bundle over a finite CW complex. Write $p:\mathbb P(V)\to X$ for the bundle of lines and $L$ for its tautological line. For a homotopy commutative ring spectrum $E$ with a complex orientation, put $x=c_1^E(L)$. Then

$$
(a_0,\ldots,a_{r-1})\longmapsto \sum_{i=0}^{r-1}p^*a_i\,x^i
$$

is an isomorphism from $\bigoplus_{i=0}^{r-1}E^{*-2i}(X)$ to $E^*(\mathbb P(V))$ as a graded $E^*(X)$-module. The powers restrict to a basis on each projective fibre by the finite projective-space calculation: on a fibre $c_1^E(L)$ is the pullback of the chosen dual tautological class by complex conjugation of projective space. This conjugation is a homeomorphism, so the powers of the class of $L$ are a basis as well.

In particular $p^*$ is injective. Iterating the construction gives a flag bundle on which $V$ has line bundle subquotients while the original cohomology still injects. This is the splitting principle used to define and compute Chern classes.

## Expansion

Prove the generalized Leray–Hirsch comparison for the projective bundle over the cells of $X$. Over each characteristic disk the bundle is trivial, so the relative comparison is the suspension of the fibre basis isomorphism. Then assemble the comparisons using the cohomology sequences of the successive skeleta.

## Depends on

- [Classifying complex vector bundles](complex-vector-bundle-classification.md)
- [Complex orientation](complex-orientation.md)
- [CW complexes](../cellular-methods/cw-complex.md)
- [Homotopy ring spectra](../stable-homotopy-theory/homotopy-ring-spectra.md)

## Proof depends on

- [Finite projective space in a complex oriented theory](complex-oriented-projective-space.md)

## Sources

- R. M. Switzer, [*Algebraic Topology—Homotopy and Homology*](https://doi.org/10.1007/978-3-642-61923-6_17), Chapter 16, [publisher preview, p. 376](https://page-one.springer.com/pdf/preview/10.1007/978-3-642-61923-6_17), Theorem 16.2 and its proof. The proof displays freeness on the powers of the class of the tautological line under the multiplicative cohomology hypotheses.
- Jacob Lurie, [*Complex-Oriented Cohomology*](https://www.math.ias.edu/~lurie/252xnotes/Lecture4.pdf), Lecture 4, Example 8, for the compatible finite projective-space basis supplied by a complex orientation.
