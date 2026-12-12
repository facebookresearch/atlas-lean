# Explicit maximum likelihood estimate for decomposable Gaussian graphical models

For a decomposable Gaussian graphical model the maximum likelihood concentration matrix is a sum of zero-padded inverses of clique covariance blocks minus those of the separators.

**Theorem (decomposable Gaussian MLE).** Let $G$ be a decomposable graph on $V=\{1,\dots,p\}$ with cliques $C_1,\dots,C_k$ in a perfect ordering and separators $S_2,\dots,S_k$, let $X^{(1)},\dots,X^{(n)}$ be i.i.d. $N_p(0,\Sigma)$ with $\Sigma$ positive definite and $(\Sigma^{-1})_{uv}=0$ for non-adjacent $u\neq v$, and let $S=\frac1n\sum_{m}X^{(m)}X^{(m)\top}$. If $n\ge\max_i|C_i|$, then with probability one each block $S_{C_i}$ is positive definite and the maximum likelihood estimate of the concentration matrix $K=\Sigma^{-1}$ in the model exists, is unique and equals

$$
\hat K=\sum_{i=1}^{k}\big[(S_{C_i})^{-1}\big]^{V}-\sum_{i=2}^{k}\big[(S_{S_i})^{-1}\big]^{V},
$$

where $[M]^{V}$ is the $p\times p$ matrix with $M$ in the rows and columns of the index set of $M$ and zeros elsewhere (an empty separator contributes $0$).

## Expansion

Dempster's characterization says the estimate is the unique positive definite $\hat\Sigma$ with $\hat\Sigma_{uv}=S_{uv}$ on the diagonal and on edges and $(\hat\Sigma^{-1})_{uv}=0$ off edges. For decomposable $G$ the Gaussian clique-separator factorization gives such a matrix explicitly, and the displayed $\hat K$ is its inverse. A good expansion adds pages for the zero-padding operator, the Gaussian version of the clique-separator formula, and the almost-sure positive definiteness of sample covariance blocks when $n\ge|C|$.

## Depends on

- [Dempster's covariance-selection MLE](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/gauss-log-lik-le-of-inv-eq-on-graph.md)
- [Pairwise Markov property of Gaussian vectors](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)
- [Partial correlation from the precision matrix](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/partial-correlation-eq.md)

## Proof depends on

- [Dempster's covariance-selection MLE](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/gauss-log-lik-le-of-inv-eq-on-graph.md)
- [Pairwise Markov property of Gaussian vectors](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/cond-indep-fun-iff-inv-apply-eq-zero.md)
- [Clique-separator factorization of laws Markov to a decomposable graph](clique-separator-factorization-on-decomposable-graphs.md)

## Sources

- S. L. Lauritzen, *Graphical Models*, Oxford Statistical Science Series 17, Clarendon Press, Oxford, 1996. Section 5.3 (Gaussian graphical models; the decomposable case). <https://doi.org/10.1093/oso/9780198522195.001.0001>
- A. P. Dempster, *Covariance selection*, Biometrics 28(1):157-175, 1972. Sections 2-4 (maximum likelihood under zero constraints on the concentration matrix). <https://doi.org/10.2307/2528966>
