# Ravikumar-Wainwright-Lafferty: l1-regularized logistic regression recovers the Ising graph

Node-wise l1-regularized logistic regression recovers the signed neighbourhoods of a high-dimensional Ising model with high probability at the stated sample sizes, of order d cubed log p, and minimum signals, under dependency and incoherence conditions on the Fisher information.

**Theorem (Ravikumar–Wainwright–Lafferty).** Let $X\in\{-1,1\}^p$ follow a zero-field Ising model $P_{\theta^\ast}(x)\propto\exp(\sum_{(s,t)\in E}\theta^\ast_{st}x_sx_t)$ on a graph $G=(V,E)$ with maximum degree $d$. For a node $r$ with neighbourhood $S$, let $Q^\ast=-\mathbb E_{\theta^\ast}[\nabla^2_\theta\log P_{\theta}(X_r\mid X_{\setminus r})|_{\theta=\theta^\ast}]=\mathbb E_{\theta^\ast}\big[\operatorname{sech}^2(\langle\theta^\ast_{\setminus r},X_{\setminus r}\rangle)\,X_{\setminus r}X_{\setminus r}^\top\big]$ be the (positive semidefinite) Fisher information of the conditional logistic model, where $\log P_\theta(x_r\mid x_{\setminus r})=x_ru-\log(2\cosh u)$ with $u=\langle\theta_{\setminus r},x_{\setminus r}\rangle$. Assume for every $r$: (A1) $\Lambda_{\min}(Q^\ast_{SS})\ge C_{\min}>0$ and $\Lambda_{\max}(\mathbb E_{\theta^\ast}[X_{\setminus r}X_{\setminus r}^\top])\le D_{\max}$; (A2) $\|Q^\ast_{S^cS}(Q^\ast_{SS})^{-1}\|_\infty\le1-\alpha$ for some $\alpha\in(0,1]$. Given $n$ i.i.d. samples, let $\hat\theta_{\setminus r}$ solve

$$
\min_{\theta\in\mathbb R^{p-1}}\Big\{-\frac1n\sum_{i=1}^{n}\log P_\theta\big(x^{(i)}_r\mid x^{(i)}_{\setminus r}\big)+\lambda_n\|\theta\|_1\Big\},\qquad \lambda_n\ge\frac{16(2-\alpha)}{\alpha}\sqrt{\frac{\log p}{n}},
$$

and let $\hat N_\pm(r)$ be its signed support. Then there are constants $L,K>0$ depending only on $C_{\min},D_{\max},\alpha$ such that if $n>Ld^3\log p$, with probability at least $1-2\exp(-K\lambda_n^2n)$: for every $r$ the problem has a unique solution, $\hat N_\pm(r)$ contains no edge outside the true neighbourhood, and it contains, with the correct sign, every edge $(r,t)$ with $|\theta^\ast_{rt}|\ge\frac{10}{C_{\min}}\sqrt d\,\lambda_n$. Consequently, if also $n\lambda_n^2\to\infty$ and all nonzero couplings satisfy this lower bound, the signed graph is recovered with probability tending to one.

## Expansion

For each node, a primal-dual witness argument shows that the restricted logistic problem on the true support has a solution whose dual certificate is strictly feasible off the support, using concentration of the empirical Fisher information, controlled by (A1), and of the score; a union bound over the $p$ nodes gives the graph. A good expansion adds pages for the conditional logistic form of the Ising model, the primal-dual witness construction and the concentration lemmas for the sample Fisher information.

## Depends on

- [Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov](../hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-pairwise-markov.md)
- [Gibbs factorization](../markov-random-fields-gibbs-factorization-and-the/gibbs-factorization.md)

## Proof depends on

- [Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov](../hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-pairwise-markov.md)
- [Gibbs factorization](../markov-random-fields-gibbs-factorization-and-the/gibbs-factorization.md)

## Sources

- P. Ravikumar, M. J. Wainwright, J. D. Lafferty, *High-dimensional Ising model selection using l1-regularized logistic regression*, The Annals of Statistics 38(3):1287-1319, 2010 (numbering as in arXiv:1010.0311v1). Section 3.1, conditions (A1)-(A2), Theorem 1 and Corollary 1. <https://doi.org/10.1214/09-AOS691>
