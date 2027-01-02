# Lagrange identity at the endpoints

If $f,g$ belong to the maximal domain $D(\tau)$ of the Sturm–Liouville expression on $(a,b)$, the limits defining $W_a(\overline g,f)$ and $W_b(\overline g,f)$ exist. Since the coefficients are real, $D(\tau)$ is closed under complex conjugation; thus $W_a(f,g)$ and $W_b(f,g)$ exist for every pair of maximal-domain functions. Write $\langle h,k\rangle_r=\int_I\overline{h(x)}k(x)r(x)\,dx$ for the weighted inner product. Then

$$
\langle g,\tau f\rangle_r-\langle\tau g,f\rangle_r
=W_a(\overline g,f)-W_b(\overline g,f).
$$

## Depends on

- [Sturm–Liouville expression with locally integrable coefficients](sturm-liouville-expression-with-locally-integrable-coefficients.md)
- [Maximal domain of the Sturm–Liouville expression](maximal-domain-in-the-weighted-square-integrable-space.md)
- [Endpoint Wronskians on the maximal domain](endpoint-wronskians-on-the-maximal-domain.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): take $p=2$ and use the measure $r(x)\,dx$ on $I$.
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): integration over $I$ with its weighted measure, also when an endpoint is infinite.

## Proof depends on

- [Lagrange identity on an interior subinterval](interior-lagrange-identity-in-quasi-derivatives.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): exponents $2,2$ give integrability of the absolute values of both products for $r\,dx$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): pass to each endpoint with the other end of the integral fixed.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=230), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, p. 218, passage from (9.4) to (9.7) on the maximal domain (9.3); §9.1, p. 217, (9.2), for the weighted inner product.
