# Generator action on a tilted Jacobi function

Let $\mathcal L$ and $\mathcal L_0$ be the selected and neutral multi-allelic backward differential operators, respectively, and let $S_{\mathbf n}^{\theta,\sigma}=e^{-F/2}P_{\mathbf n}^{\theta}$ be a tilted Jacobi function for the same parameters. Define the polynomial $Q$ by

$$
Q(x)=\frac12\left[\sum_{i=1}^K x_i\sigma_i(x)^2+\sum_{i=1}^K\theta_i\sigma_i(x)+\sum_{i=1}^K x_i\sigma_{ii}-(1+\theta_*)F(x)-F(x)^2\right].
$$

For every $\mathbf n\in\{0,1,2,\ldots\}^{K-1}$ and every $x$ in the interior of the simplex, the differential expressions satisfy

$$
e^{F(x)/2}\mathcal L S_{\mathbf n}^{\theta,\sigma}(x)=\mathcal L_0 P_{\mathbf n}^{\theta}(x)-Q(x)P_{\mathbf n}^{\theta}(x).
$$

## Depends on

- [Multi-allelic Wright–Fisher generator with diploid selection](multi-allele-selection-generator.md)
- [Exponentially tilted Jacobi functions on the allele-frequency simplex](tilted-multivariate-jacobi-functions.md)

## Proof depends on

None.

## Sources

- M. Steinrücken, Y. X. R. Wang and Y. S. Song, "An explicit transition density expansion for a multi-allelic Wright–Fisher diffusion with general diploid selection", Theoretical Population Biology 83 (2013), 1–14, doi:10.1016/j.tpb.2012.10.006, Section 4, equation (25) and the formula for Q, and Appendix D, product-rule expansion and cancellation using (D.1)–(D.2).
