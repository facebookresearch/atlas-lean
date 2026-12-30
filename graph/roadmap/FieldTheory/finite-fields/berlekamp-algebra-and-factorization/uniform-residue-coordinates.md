# A uniform Berlekamp element has independent scalar coordinates

Let $F$ have $q$ elements, let $f\in F[X]$ be monic and square-free of positive degree with $r$ monic irreducible factors, and choose an $F$-basis $\beta_1,\ldots,\beta_r$ of $B_f$. Choose the scalars $c_1,\ldots,c_r$ independently and uniformly in $F$. Then $\beta=\sum_i c_i\beta_i$ is uniform in $B_f$; its $r$ Chinese remainder coordinates are mutually independent and each is uniform on the scalar copy of $F$ in the corresponding factor field.

## Depends on

- [The Berlekamp subalgebra](fixed-subalgebra.md)
- [Chinese remainder coordinates of the Berlekamp subalgebra](chinese-remainder-coordinates.md)
- [A basis of the fixed algebra counts irreducible factors](dimension-counts-the-factors.md)
- [Uniform distribution on a finite type](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Chinese remainder coordinates of the Berlekamp subalgebra](chinese-remainder-coordinates.md)
- [A basis of the fixed algebra counts irreducible factors](dimension-counts-the-factors.md)
- [Uniform distribution on a finite type](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Joint law of a finite independent family of random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [A tuple with product law has independent coordinates](../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/i-indep-fun-and-has-law-of-has-law-tuple.md)
- [Uniform measure on a finite product](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-measure-on-a-finite-product.md)
- [Probability of an event under the uniform distribution](../../../Probability/distributions/discrete/discrete-uniform-distribution/to-measure-uniform-fintype-apply.md)

## Expansion

It remains to identify the law after the change from basis coordinates to Chinese remainder coordinates: the bijection of finite sets must carry the uniform product law on the input tuples to the uniform product law on the output tuples. The product-law criterion then gives independence and the uniform marginal laws.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §20.5, Stage 2, pp. 540–541, choice by random basis coefficients and distribution of the Chinese remainder coordinates.
