# SDP distance estimation away from the mean

Let $d,k\ge 1$ be integers, let $Z=(Z_1,\ldots,Z_k)\in(\mathbb R^d)^k$, let $x,\mu\in\mathbb R^d$, and let $\rho>0$. Use the Euclidean norm and inner product. For a center $z\in\mathbb R^d$ and threshold $r>0$, define $M(z,r;Z)$ as the maximum of $\sum_{i=1}^k X_{b_i,b_i}$ over real symmetric positive semidefinite matrices $X$ with pairwise distinct row and column labels $0,b_1,\ldots,b_k,v_1,\ldots,v_d$. Write $w_i(X)=(X_{b_i,v_j})_{j=1}^d$ for $1\le i\le k$. The constraints are $X_{00}=1$, $\sum_{j=1}^d X_{v_j,v_j}=1$, and, for every $1\le i\le k$, $X_{0,b_i}=X_{b_i,b_i}$ and $\langle w_i(X),Z_i-z\rangle\ge rX_{b_i,b_i}$. Suppose $M(\mu,\rho;Z)\le k/20$ and $D=\|x-\mu\|_2\ge 20\rho$. The set $\{r>0:M(x,r;Z)\ge 9k/10\}$ has a largest element $s$, and it satisfies

$$
\frac{19}{20}D\le s\le\frac54 D.
$$

## Depends on

- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)

## Proof depends on

- [Selector overlap under deterministic SDP centrality](sdp-centrality-selector-overlap.md)

## Sources

- Y. Cherapanamjeri, N. Flammarion, and P. L. Bartlett, "Fast Mean Estimation with Sub-Gaussian Rates", Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 786–806, Section 4.1 (MT and Algorithm 4), Remark 6, Lemma 9, Appendix A (Lemma 12), and Appendix E. https://proceedings.mlr.press/v99/cherapanamjeri19b/cherapanamjeri19b.pdf
