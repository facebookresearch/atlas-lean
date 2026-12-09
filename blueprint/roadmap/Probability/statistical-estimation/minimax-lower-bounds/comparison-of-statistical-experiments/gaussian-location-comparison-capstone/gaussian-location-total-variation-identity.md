# Exact total-variation distance between shifted real Gaussians

For any standard deviation `$\sigma > 0$` and shift `$h \in \mathbb{R}$`, the total-variation distance between `$N(0, \sigma^2)$` and `$N(h, \sigma^2)$` equals `$d_{\mathrm{TV}}(N(0, \sigma^2), N(h, \sigma^2)) = 2\Phi\bigl(\frac{|h|}{2\sigma}\bigr) - 1$`, where `$\Phi$` is the standard normal cumulative distribution function.

Let `$\sigma > 0$`, `$h \in \mathbb{R}$`, and `$\Phi(t) = N(0, 1)((-\infty, t])$` be the standard normal cumulative distribution function. Then

$$
d_{\mathrm{TV}}\bigl(N(0, \sigma^2),\, N(h, \sigma^2)\bigr) = \sup_{B \in \mathcal{B}(\mathbb{R})} \bigl|N(0, \sigma^2)(B) - N(h, \sigma^2)(B)\bigr| = 2\Phi\!\left(\frac{|h|}{2\sigma}\right) - 1,
$$

and equivalently in total-variation (`$L^1$`) norm,

$$
\bigl\|N(0, \sigma^2) - N(h, \sigma^2)\bigr\|_1 = 4\Phi\!\left(\frac{|h|}{2\sigma}\right) - 2.
$$

For `$h > 0$`, the supremum over Borel events is attained at the half-line `$A = [h/2, \infty)$`.

## Expansion

Statement prerequisites:

- [Total variation distance between finite measures](../../../../convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Total variation norm is twice the supremum over events](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)
- [Cdf gaussian Real eq std](../../../../distributions/continuous/continuity-of-the-gaussian-cdf/cdf-gaussian-real-eq-std.md)

Proof prerequisites:

- [Total variation is attained at a Hahn set](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/total-variation-dist-eq-of-is-hahn-decom.md)
- [Total variation norm is twice the supremum over events](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)
- [Cdf gaussian Real eq std](../../../../distributions/continuous/continuity-of-the-gaussian-cdf/cdf-gaussian-real-eq-std.md)

## Sources

- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 7.5, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Chapter 2, Section 2.4, [DOI:10.1007/b13794](https://doi.org/10.1007/b13794).
