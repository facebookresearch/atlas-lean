# Projective bundle theorem

Let $V\to X$ be a rank $r>0$ complex vector bundle over a finite CW complex. Write $p:\mathbb P(V)\to X$ for the bundle of lines and $L$ for its tautological line. If $E$ is complex oriented and $x=c_1^E(L)$, then

$$
(a_0,\ldots,a_{r-1})\longmapsto \sum_{i=0}^{r-1}p^*a_i\,x^i
$$

is an isomorphism from $\bigoplus_{i=0}^{r-1}E^{*-2i}(X)$ to $E^*(\mathbb P(V))$ as a graded $E^*(X)$-module. The powers restrict to a basis on each projective fibre by the finite projective-space calculation: on a fibre $c_1^E(L)$ is the pullback of the chosen dual tautological class by complex conjugation of projective space. This conjugation is a homeomorphism, so the powers of the class of $L$ are a basis as well. The fibre basis allows the calculation over the cells of the base.

In particular $p^*$ is injective. Iterating the construction gives a flag bundle on which $V$ has line bundle subquotients while the original cohomology still injects. This is the splitting principle used to define and compute Chern classes.

## Depends on

- [Complex orientation](complex-orientation.md)

## Proof depends on

- [Finite projective space in a complex oriented theory](complex-oriented-projective-space.md)

## Sources

- J. F. Adams, [*Stable Homotopy and Generalised Homology*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Adams-SHGH-latex2.pdf), Part II, §4, “Calculations in E-Homology and Cohomology.”
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), Lemma 4.1.4, for the projective-space calculation.
