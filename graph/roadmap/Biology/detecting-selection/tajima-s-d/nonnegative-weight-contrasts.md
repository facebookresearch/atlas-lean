# Contrasts of nonnegative normalized weights

Fix a sample size $n\ge 2$. A real vector $\Omega$ indexed by $1\le i<n$ can be
written as $w-w'$ with $w_i,w'_i\ge 0$ and $\sum_i w_i=\sum_i w'_i=1$ if and only if

$$
\sum_i\Omega_i=0,\qquad
\sum_{\Omega_i>0}\Omega_i\le 1,\qquad
\sum_{\Omega_i<0}\Omega_i\ge -1.
$$

For a zero-sum vector either of the two bounds suffices. The zero vector corresponds
to identical weights.

In the standard neutral model with an outgroup, let $\xi_i$ be the square-integrable
count of sites with $i$ derived copies, with $E[\xi_i]=\theta/i$ for the scaled locus
mutation rate $\theta$. For any such contrast put $X=\sum_i i\Omega_i\xi_i$. If
$\operatorname{Var}(X)>0$, then $\Omega\ne 0$ and the linear test
$X/\sqrt{\operatorname{Var}(X)}$ is the standardized difference of two unbiased
estimators of $\theta$ with nonnegative normalized weights. It has mean zero and
variance one.

## Depends on

- [Achaz's weighted estimator](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/theta-weighted.md)
- [General linear neutrality tests](../linear-and-optimal-neutrality-tests/general-linear-neutrality-tests-and-weight-consistent-scaling.md)

## Proof depends on

- [Achaz's unbiasedness](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/integral-theta-weighted.md)
- [A test from two estimators](../linear-and-optimal-neutrality-tests/linear-neutrality-test-sub.md)
- [Linear neutrality tests are centred](../linear-and-optimal-neutrality-tests/integral-linear-neutrality-test.md)
- [Linear neutrality tests have variance one](../linear-and-optimal-neutrality-tests/variance-linear-neutrality-test.md)

## Expansion

Separate the finite-vector representation criterion from its application to a
positive-variance spectrum statistic.

## Sources

- G. Achaz, *Frequency spectrum neutrality tests: one for all and all for one*, Genetics 183 (2009), 249–258, [author manuscript of 21 July 2009](https://smile.cnrs.fr/people/achaz/achaz_hdr.pdf#page=117), pp. 5–7, Eqs. (2), (5)–(6), (8)–(9) and the text following (9), for the neutral mean, weight and contrast conventions. The representation criterion and its application above are derived here.
