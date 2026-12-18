# Spectral clustering works on well-clustered graphs

When the gap $\lambda_{k+1}/\rho(k)$ is at least of order $k^3$, spectral embedding followed by any approximate k-means algorithm recovers each optimal cluster up to a small fraction of its volume.

**Theorem (Peng–Sun–Zanetti).** Let $G$ be a finite connected weighted graph with normalized Laplacian eigenvalues $0=\lambda_1\le\cdots\le\lambda_n$ and $k$-way expansion $\rho(k)=\min_{\text{partitions }S_1,\dots,S_k}\max_i\phi_G(S_i)$, attained by $\{S_i\}$. Suppose the gap

$$
\Upsilon=\frac{\lambda_{k+1}}{\rho(k)}
$$

satisfies $\Upsilon\ge C k^3$ for a sufficiently large universal constant $C$. Let $F:V\to\mathbb R^k$ be the spectral embedding by the bottom $k$ eigenvectors of the normalized Laplacian, with degree normalization, and let $\{A_i\}_{i=1}^k$ be the partition returned by any k-means algorithm on $\{F(u)\}$ that achieves an $\mathrm{APT}$-approximation of the optimal k-means cost (weighted by degrees). Then, after relabeling,

$$
\phi_G(A_i)=O\big(\phi_G(S_i)+\mathrm{APT}\cdot k^3\,\Upsilon^{-1}\big),\qquad\operatorname{vol}(A_i\triangle S_i)=O\big(\mathrm{APT}\cdot k^3\,\Upsilon^{-1}\big)\operatorname{vol}(S_i).
$$

## Expansion

Prove a structure theorem: under $\Upsilon>k$, each normalized cluster indicator is within $1/\Upsilon$ in squared norm of the span of the bottom $k$ eigenvectors, and conversely each eigenvector is within $k/\Upsilon$ of the span of indicators. Deduce that embedded points of one cluster concentrate near a center and centers of different clusters are well separated. Bound the k-means cost of the true partition and use the approximation guarantee to show that any near-optimal k-means partition misplaces little volume.

## Depends on

- [Cheeger's inequality, hard direction](../../../../GraphTheory/algebraic-graph-theory/part-02/conductance-and-cheeger-s-inequality/exists-threshold-cut-le-sqrt.md)
- [The k-means cost](../k-means-clustering/cost.md)
- [Higher-order Cheeger inequalities for multiway spectral partitioning](higher-order-cheeger-inequalities.md)

## Proof depends on

- [Cheeger's inequality, hard direction](../../../../GraphTheory/algebraic-graph-theory/part-02/conductance-and-cheeger-s-inequality/exists-threshold-cut-le-sqrt.md)
- [The k-means cost](../k-means-clustering/cost.md)
- [Higher-order Cheeger inequalities for multiway spectral partitioning](higher-order-cheeger-inequalities.md)

## Sources

- R. Peng, H. Sun and L. Zanetti, *Partitioning well-clustered graphs: spectral clustering works!*, SIAM Journal on Computing 46(2) (2017), structure theorem and the approximation guarantee for spectral k-means. <https://doi.org/10.1137/15M1047209>
