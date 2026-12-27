# Alignment of the signed spectral SDP direction

Let $d,k\ge 1$ be integers, let $Z=(Z_1,\ldots,Z_k)\in(\mathbb R^d)^k$, let $x,\mu\in\mathbb R^d$, and let $\rho>0$. Use the Euclidean norm and inner product. For a center $z\in\mathbb R^d$ and threshold $r>0$, define $M(z,r;Z)$ as the maximum of $\sum_{i=1}^k X_{b_i,b_i}$ over real symmetric positive semidefinite matrices $X$ with pairwise distinct row and column labels $0,b_1,\ldots,b_k,v_1,\ldots,v_d$. Write $w_i(X)=(X_{b_i,v_j})_{j=1}^d$ for $1\le i\le k$. The constraints are $X_{00}=1$, $\sum_{j=1}^d X_{v_j,v_j}=1$, and, for every $1\le i\le k$, $X_{0,b_i}=X_{b_i,b_i}$ and $\langle w_i(X),Z_i-z\rangle\ge rX_{b_i,b_i}$. Assume $M(\mu,\rho;Z)\le k/20$ and $D=\|x-\mu\|_2\ge 20\rho$. Set $s=\max\{r>0:M(x,r;Z)\ge 9k/10\}$. Take any optimizer $X$ at center $x$ and threshold $s$, and choose a unit eigenvector $y\in\mathbb R^d$ for the largest eigenvalue of the direction block $(X_{v_j,v_\ell})_{1\le j,\ell\le d}$. Let $g=y$ if $\langle Z_i-x,y\rangle\ge 0$ for at least $9k/10$ indices $i\in\{1,\ldots,k\}$, and let $g=-y$ otherwise. Then

$$
\langle g,\mu-x\rangle\ge \frac{D}{15}.
$$

## Depends on

- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)
- [SDP distance estimation away from the mean](sdp-distance-away-from-mean.md)

## Proof depends on

- [Selector overlap under deterministic SDP centrality](sdp-centrality-selector-overlap.md)

## Sources

- Y. Cherapanamjeri, N. Flammarion, and P. L. Bartlett, "Fast Mean Estimation with Sub-Gaussian Rates", Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 786–806, Section 4.1 (MT and Algorithm 5), Lemma 10, and Appendix F. https://proceedings.mlr.press/v99/cherapanamjeri19b/cherapanamjeri19b.pdf
