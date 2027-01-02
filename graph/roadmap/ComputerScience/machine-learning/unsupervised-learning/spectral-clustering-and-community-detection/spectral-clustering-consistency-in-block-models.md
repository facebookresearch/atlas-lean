# Lei-Rinaldo consistency of spectral clustering in stochastic block models

Spectral clustering with eigenvectors ordered by absolute eigenvalue recovers stochastic block model communities consistently when the maximum expected degree grows at least logarithmically and the error bound below tends to zero.

**Theorem (Lei–Rinaldo).** Let $A$ be the adjacency matrix of a stochastic block model on $n$ nodes with $K$ communities $G_1,\dots,G_K$ of sizes $n_1,\dots,n_K$, membership matrix $\Theta\in\{0,1\}^{n\times K}$ and connectivity matrix $B\in[0,1]^{K\times K}$ of full rank $K$, and let $P=\Theta B\Theta^\top$ (diagonal included), so $A_{ij}\sim\operatorname{Bernoulli}(P_{ij})$ independently for $i<j$. Let $\alpha_n=\max_{k,l}B_{kl}$ and let $\gamma_n$ be the smallest nonzero singular value (smallest absolute nonzero eigenvalue) of $P$, and suppose $n\alpha_n\ge c_0\log n$. Let $\hat U\in\mathbb R^{n\times K}$ contain orthonormal eigenvectors of $A$ for its $K$ eigenvalues of largest absolute value, and let $\hat\Theta$ be obtained by a $(1+\varepsilon)$-approximate k-means algorithm on the rows of $\hat U$. Then there are constants $c,C>0$ depending on $c_0$ such that, if

$$
(2+\varepsilon)\frac{K\,n\,\alpha_n}{\gamma_n^2}<c,
$$

then with probability at least $1-n^{-1}$ there are subsets $S_k\subseteq G_k$ and a single permutation of the labels under which all nodes outside $\bigcup_kS_k$ are correctly clustered and

$$
\sum_{k=1}^K\frac{|S_k|}{n_k}\le C\,(2+\varepsilon)\,\frac{K\,n\,\alpha_n}{\gamma_n^2}.
$$

The degree-corrected block model, with spherical k-median clustering of row-normalized eigenvectors, is treated separately in the source under additional assumptions.

## Expansion

Prove a spectral norm bound $\|A-P\|\le C\sqrt{n\alpha_n}$ with probability at least $1-n^{-1}$ when $n\alpha_n\ge c_0\log n$, via a combinatorial count of light and heavy pairs (sharper than matrix Bernstein); the zero diagonal of $A$ adds at most $\alpha_n$. Apply the Davis–Kahan theorem to the eigenspaces for the $K$ largest absolute eigenvalues, using the gap $\gamma_n$ of $P$ (eigenvalues of $P$ can be negative, which is why absolute order is used). The leading eigenvectors of $P$ have exactly $K$ distinct rows; show that an approximate k-means solution can misplace only rows whose fitted k-means centre is far from the aligned population row, relative to the separation of the distinct population rows, and count them.

## Depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)
- [Davis–Kahan sin θ theorem with a population eigengap](../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/davis-kahan-sin-theta-theorem.md)

## Proof depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)
- [Davis–Kahan sin θ theorem with a population eigengap](../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/davis-kahan-sin-theta-theorem.md)

## Sources

- J. Lei and A. Rinaldo, *Consistency of spectral clustering in stochastic block models*, Annals of Statistics 43(1) (2015), Theorem 3.1 and Algorithm 1 (block model) and the degree-corrected results. <https://doi.org/10.1214/14-AOS1274>
