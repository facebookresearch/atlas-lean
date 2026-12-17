# Dirichlet orthogonality and norms of simplex Jacobi polynomials

Let $K\ge 2$ be an integer and let $\theta\in(0,\infty)^K$. On the interior of $\Delta_{K-1}=\{x\in[0,\infty)^{K-1}:\sum_{i=1}^{K-1}x_i\le 1\}$, set $x_K=1-\sum_{i=1}^{K-1}x_i$ and let $\Pi_0(x)=\prod_{i=1}^Kx_i^{\theta_i-1}$ be the unnormalized Dirichlet weight. For $n,m\in\mathbb N_0^{K-1}$, the simplex Jacobi polynomials satisfy

$$
\int_{\Delta_{K-1}}P_n^\theta(x)P_m^\theta(x)\Pi_0(x)\,dx=\delta_{n,m}C_n^\theta,\qquad C_n^\theta=\prod_{j=1}^{K-1}c_{n_j}(\theta_j,\Theta_j+2N_j).
$$

Here $dx$ is Lebesgue measure in the first $K-1$ coordinates, $\delta_{n,m}$ is one when the two multi-indices agree and zero otherwise, and $N_j=\sum_{i=j+1}^{K-1}n_i$ and $\Theta_j=\sum_{i=j+1}^K\theta_i$. For $a,b>0$ and $q\in\mathbb N_0$, with $\Gamma$ denoting the gamma function, the constants are

$$
c_q(a,b)=\begin{cases}
\dfrac{\Gamma(a)\Gamma(b)}{\Gamma(a+b)},&q=0,\\
\dfrac{\Gamma(q+a)\Gamma(q+b)}{(2q+a+b-1)\Gamma(q+a+b-1)\Gamma(q+1)},&q\ge 1.
\end{cases}
$$

## Depends on

- [Multivariate Jacobi polynomials on the simplex](multivariate-jacobi-on-the-simplex.md)

## Proof depends on

- [Orthonormal normalization of shifted Jacobi polynomials](jacobi-and-gegenbauer-polynomials-on-0-1.md)

## Sources

- M. Steinrücken, Y. X. R. Wang and Y. S. Song, "An explicit transition density expansion for a multi-allelic Wright–Fisher diffusion with general diploid selection", Theoretical Population Biology 83 (2013), 1–14, doi:10.1016/j.tpb.2012.10.006, Section 2.3, equation (9); Section 3.1, Lemma 2 and equations (13)–(14); Appendix A, proof of Lemma 2.
