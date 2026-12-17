# Jacobi eigenfunctions of the neutral multi-allele generator

Let $K\ge 2$ be an integer, let $\theta\in(0,\infty)^K$, and set $|\theta|=\sum_{i=1}^K\theta_i$. Let $\mathcal L_0$ be the neutral $K$-allele Wright–Fisher backward generator with parent-independent mutation parameters $\theta$, acting on polynomials in the first $K-1$ simplex coordinates. Use the convention in which the coefficient of $\partial_i\partial_j$ in the double sum is $x_i(\delta_{ij}-x_j)/2$ and the coefficient of $\partial_i$ is $(\theta_i-|\theta|x_i)/2$, where $1\le i,j\le K-1$ and $\delta_{ij}$ is the Kronecker delta. For every $n\in\mathbb N_0^{K-1}$, the simplex Jacobi polynomial $P_n^\theta$ satisfies

$$
\mathcal L_0P_n^\theta=-\frac{|n|(|n|-1+|\theta|)}{2}P_n^\theta,\qquad |n|=\sum_{i=1}^{K-1}n_i.
$$

## Depends on

- [Multivariate Jacobi polynomials on the simplex](multivariate-jacobi-on-the-simplex.md)
- [The K-allele generator with parent-independent mutation](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)

## Proof depends on

- [Neutral Wright–Fisher generator in stick-breaking coordinates](neutral-stick-breaking-generator.md)
- [Jacobi eigenbasis of the Wright–Fisher generator with mutation](../wright-fisher-diffusion-with-mutation/jacobi-eigenbasis-with-mutation.md)

## Sources

- M. Steinrücken, Y. X. R. Wang and Y. S. Song, "An explicit transition density expansion for a multi-allelic Wright–Fisher diffusion with general diploid selection", Theoretical Population Biology 83 (2013), 1–14, doi:10.1016/j.tpb.2012.10.006, Section 3.3, Lemma 5 and equation (18); Appendix A, proof of Lemma 5, using Section 2.3, equation (8), and Appendix B, equation (B.2).
