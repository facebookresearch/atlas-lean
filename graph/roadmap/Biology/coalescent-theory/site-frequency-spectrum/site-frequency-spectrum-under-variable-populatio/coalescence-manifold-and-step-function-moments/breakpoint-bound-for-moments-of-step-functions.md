# Breakpoint bound for moments of nonnegative step functions

Let $A$ be a finite set of natural numbers and $k$ a natural number. The [moment cone](../../../../../Geometry/convex-geometry/convex-cones/sparse-moment-cones/moment-cone.md) $M(A)\subseteq\mathbb R^A$ is the closure of the set of moment vectors $\big(\int_{[0,1]}x^a\,d\mu\big)_{a\in A}$ of the nonnegative Borel measures $\mu$ on $[0,1]$ for which these integrals are finite. Let $M_k(A)\subseteq\mathbb R^A$ be the [closure of the set of moment vectors](../../../../../Geometry/convex-geometry/convex-cones/sparse-moment-cones/step-moments.md) $\big(\int_0^1x^af(x)\,dx\big)_{a\in A}$ of the nonnegative [step functions](../../../../../Geometry/convex-geometry/convex-cones/sparse-moment-cones/step-densities.md) $f$ on $[0,1]$ with at most $k$ breakpoints in $(0,1)$, that is, with at most $k+1$ constant pieces. Then

$$
M_k(A)=M(A)\quad\text{if and only if}\quad k\ge|A|-1.
$$

So, up to closure, the moments of a nonnegative measure with exponents in $A$ are matched by a step function with at most $|A|-1$ breakpoints. For $|A|\ge2$ this number cannot be lowered; for $|A|\le1$ constant functions suffice.

## Sources

- Z. Rosen, G. Scholten, C. Vinzant, "Sparse moments of univariate step functions and allele frequency spectra", arXiv:2012.14467 (2020), Lemma 1.2, Theorem 1.5, Propositions 1.6 and 1.8, Corollary 1.9, Lemma 1.11, Corollary 1.12, <https://doi.org/10.48550/arXiv.2012.14467>; published in *Vietnam Journal of Mathematics* 50(2) (2022) 523–544, <https://doi.org/10.1007/s10013-022-00548-5>. Locators follow arXiv v1.
