# Exponentially tilted Jacobi functions on the allele-frequency simplex

Use the multi-allelic simplex $\Delta$, positive mutation parameters $\theta$, and mean fitness $F$ of the generator with diploid selection. For each $\mathbf n=(n_1,\ldots,n_{K-1})\in\{0,1,2,\ldots\}^{K-1}$ and $1\le j\le K-1$, put $s_j=1-\sum_{i<j}x_i$, $N_j=\sum_{i=j+1}^{K-1}n_i$, and $\Theta_j=\sum_{i=j+1}^{K}\theta_i$. Empty sums are zero. For $a,b>0$ and an integer $n\ge0$, use the shifted Jacobi polynomial $R_n^{(a,b)}$ of degree $n$, orthogonal to all lower-degree polynomials for the weight $z^{a-1}(1-z)^{b-1}$ on $[0,1]$, scaled by $R_n^{(a,b)}(1)=\prod_{r=0}^{n-1}(b+r)/(r+1)$, with the empty product equal to $1$. Define

$$
P_{\mathbf n}^{\theta}(x)=\prod_{j=1}^{K-1}s_j^{n_j}R_{n_j}^{(\theta_j,\Theta_j+2N_j)}(x_j/s_j),\qquad S_{\mathbf n}^{\theta,\sigma}(x)=e^{-F(x)/2}P_{\mathbf n}^{\theta}(x).
$$

Each factor in the product for $P_{\mathbf n}^{\theta}$ is evaluated as a polynomial in $s_j,x_j$ after clearing its denominator by the displayed $s_j^{n_j}$; this specifies the values also where $s_j=0$.

## Depends on

- [Multi-allelic Wright–Fisher generator with diploid selection](multi-allele-selection-generator.md)
- [Orthonormal normalization of shifted Jacobi polynomials](jacobi-and-gegenbauer-polynomials-on-0-1.md)

## Proof depends on

None.

## Sources

- M. Steinrücken, Y. X. R. Wang and Y. S. Song, "An explicit transition density expansion for a multi-allelic Wright–Fisher diffusion with general diploid selection", Theoretical Population Biology 83 (2013), 1–14, doi:10.1016/j.tpb.2012.10.006, Section 2.3, Section 3.1, Definition 1, and Section 4, equation (22).
