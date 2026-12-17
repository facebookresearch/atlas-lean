# Multivariate Jacobi polynomials on the simplex

Let $K\ge 2$ be an integer, let $\theta\in(0,\infty)^K$, and let $n\in\mathbb N_0^{K-1}$, where $\mathbb N_0=\{0,1,2,\ldots\}$. For $a,b>0$ and $q\in\mathbb N_0$, write $R_q^{(a,b)}$ for the degree-$q$ shifted Jacobi polynomial orthogonal to every polynomial of lower degree for the weight $u^{a-1}(1-u)^{b-1}$ on $(0,1)$, with $R_q^{(a,b)}(1)=\prod_{r=0}^{q-1}(b+r)/q!$. For $1\le j\le K-1$, put $N_j=\sum_{i=j+1}^{K-1}n_i$ and $\Theta_j=\sum_{i=j+1}^K\theta_i$. At a point $x\in\mathbb R^{K-1}$ with $x_i>0$ for all $1\le i\le K-1$ and $\sum_{i=1}^{K-1}x_i<1$, put $s_j=1-\sum_{i=1}^{j-1}x_i$ and use the stick-breaking coordinates $\xi_j=x_j/s_j$. Define

$$
P_n^\theta(x)=\prod_{j=1}^{K-1}(1-\xi_j)^{N_j}R_{n_j}^{(\theta_j,\Theta_j+2N_j)}(\xi_j).
$$

Empty sums are zero and empty products are one. On the boundary of the closed simplex $\{x\in[0,\infty)^{K-1}:\sum_{i=1}^{K-1}x_i\le 1\}$, use the polynomial extension: the prefactors together equal $\prod_{j=1}^{K-1}s_j^{n_j}$, so each $s_j^{n_j}R_{n_j}^{(\theta_j,\Theta_j+2N_j)}(x_j/s_j)$ can be expanded as a polynomial before evaluation.

## Depends on

- [Orthonormal normalization of shifted Jacobi polynomials](jacobi-and-gegenbauer-polynomials-on-0-1.md)

## Proof depends on

None.

## Sources

- M. Steinrücken, Y. X. R. Wang and Y. S. Song, "An explicit transition density expansion for a multi-allelic Wright–Fisher diffusion with general diploid selection", Theoretical Population Biology 83 (2013), 1–14, doi:10.1016/j.tpb.2012.10.006, Section 2.3 (modified univariate Jacobi convention), Section 3.1, Definition 1, and Appendix B, equation (B.1).
