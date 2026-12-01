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
- [CW complexes](../homotopy-theory/cw-complex.md)
- [Homotopy ring spectra](../stable-homotopy-theory/homotopy-ring-spectra.md)

## Proof depends on

- [Finite projective space in a complex oriented theory](complex-oriented-projective-space.md)

## Sources

- J. F. Adams, [*Stable Homotopy and Generalised Homology*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Adams-SHGH-latex2.pdf), Part II, Lemma 2.5, for the finite projective fibre.
- R. M. Switzer, [*Algebraic Topology—Homotopy and Homology*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/switzer.pdf), Theorem 15.47 and the proof of Theorem 16.2, for the basis comparison and splitting construction.
