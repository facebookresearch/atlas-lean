# Model-selection consistency of the graphical lasso under incoherence

The graphical lasso estimates a sparse concentration matrix entrywise at the inverse tail rate of the sample covariance and, at the stated sample sizes and minimum signals, recovers its edge set, provided an incoherence condition on the Fisher information holds.

**Theorem (Ravikumar–Wainwright–Raskutti–Yu).** Let $X^{(1)},\dots,X^{(n)}$ be i.i.d. centered random vectors in $\mathbb R^p$ with covariance $\Sigma^\ast$ and concentration $\Theta^\ast=(\Sigma^\ast)^{-1}$, let $S$ be the set of pairs indexing the edges and diagonal of $\Theta^\ast$, $d$ the maximum number of nonzeros in a row of $\Theta^\ast$, $\Gamma^\ast=\Sigma^\ast\otimes\Sigma^\ast$, $K_{\Sigma^\ast}=|||\Sigma^\ast|||_\infty$ and $K_{\Gamma^\ast}=|||(\Gamma^\ast_{SS})^{-1}|||_\infty$. Assume incoherence $\max_{e\in S^c}\|\Gamma^\ast_{eS}(\Gamma^\ast_{SS})^{-1}\|_1\le1-\alpha$ with $\alpha\in(0,1]$, and the tail condition $P[|\hat\Sigma_{ij}-\Sigma^\ast_{ij}|\ge\delta]\le1/f(n,\delta)$ for all $i,j$ and $\delta\in(0,1/v_\ast]$, with $f$ increasing in $n$ and $\delta$; let $\delta_f(n,r)$ be its inverse in $\delta$ and $n_f(\delta,r)$ its inverse in $n$. Let $\hat\Theta$ be the unique minimizer, which exists when the diagonal entries of $\hat\Sigma$ are positive, over positive definite $\Theta$ of $\operatorname{tr}(\hat\Sigma\Theta)-\log\det\Theta+\lambda_n\sum_{i\ne j}|\Theta_{ij}|$ with $\lambda_n=(8/\alpha)\,\delta_f(n,p^\tau)$ for some $\tau>2$. If

$$
n>n_f\Big(1\Big/\max\big\{v_\ast,\ 6(1+8\alpha^{-1})\,d\,\max\{K_{\Sigma^\ast}K_{\Gamma^\ast},K_{\Sigma^\ast}^3K_{\Gamma^\ast}^2\}\big\},\ p^\tau\Big),
$$

then with probability greater than $1-1/p^{\tau-2}$: $\|\hat\Theta-\Theta^\ast\|_{\max}\le2(1+8\alpha^{-1})K_{\Gamma^\ast}\delta_f(n,p^\tau)$; the edge set of $\hat\Theta$ is contained in that of $\Theta^\ast$; and it contains every edge with $|\Theta^\ast_{ij}|>2(1+8\alpha^{-1})K_{\Gamma^\ast}\delta_f(n,p^\tau)$. For sub-Gaussian coordinates take the exponential tail function $f(n,\delta)=\tfrac14e^{c\,n\delta^2}$, with $c>0$ depending on the sub-Gaussian parameter (the tail condition alone also allows weaker choices, such as a multiple of $n\delta^2$, with a larger inverse); then, for $p\ge2$, $\delta_f(n,p^\tau)$ is of order $\sqrt{\tau\log p/n}$ times a factor depending on the sub-Gaussian parameter, and sign recovery holds under the corresponding beta-min condition.

## Expansion

A primal-dual witness restricted to the true support is shown to satisfy strict dual feasibility on $S^c$ using incoherence and a control of the remainder of the log-determinant Taylor expansion, together with the tail condition for $\hat\Sigma-\Sigma^\ast$ and a union bound over the $p^2$ entries, which is where $p^\tau$ enters. A good expansion adds pages for the log-determinant program, its primal-dual witness, the remainder bound and the inverse tail functions with their sub-Gaussian and polynomial instances.

## Depends on

- [Existence and uniqueness of the graphical lasso estimate](../../../../Biology/bioinformatics/aracne-gene-network-reconstruction/exists-unique-is-graphical-lasso-estimat-2.md)
- [Dempster's covariance-selection MLE](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/gauss-log-lik-le-of-inv-eq-on-graph.md)
- [Pairwise Markov property of Gaussian vectors](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)

## Proof depends on

- [Existence and uniqueness of the graphical lasso estimate](../../../../Biology/bioinformatics/aracne-gene-network-reconstruction/exists-unique-is-graphical-lasso-estimat-2.md)
- [Dempster's covariance-selection MLE](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/gauss-log-lik-le-of-inv-eq-on-graph.md)
- [Pairwise Markov property of Gaussian vectors](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)

## Sources

- P. Ravikumar, M. J. Wainwright, G. Raskutti, B. Yu, *High-dimensional covariance estimation by minimizing l1-penalized log-determinant divergence*, Electronic Journal of Statistics 5:935-980, 2011 (numbering as in arXiv:0811.3628v1). Definition 1, equations (12) and (14), Theorems 1-2. <https://doi.org/10.1214/11-EJS631>
