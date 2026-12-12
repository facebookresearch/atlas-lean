# Tensor decompositions for learning latent variable models

Anandkumar, Ge, Hsu, Kakade and Telgarsky showed that the tensor power method with deflation robustly recovers orthogonal tensor decompositions, giving a unified approach to learning latent variable models from third-order moments.

**Theorem (Anandkumar–Ge–Hsu–Kakade–Telgarsky, 2014).** Let $k \ge 2$ and $T = \sum_{i=1}^k\lambda_iv_i^{\otimes 3} \in (\mathbb{R}^k)^{\otimes 3}$, where $v_1, \ldots, v_k$ is an orthonormal basis of $\mathbb{R}^k$ and $\lambda_i > 0$; let $\lambda_{\min} = \min_i\lambda_i$ and $\lambda_{\max} = \max_i\lambda_i$, and let $\hat T = T + E$ with $E$ symmetric, and let $\epsilon > 0$ be a requested accuracy with $\|E\| \le \epsilon$ (for exact data $E = 0$ any positive $\epsilon$ may be chosen). There are universal constants $C_1 \in (0, 1/e]$ and $C_2, C_3 > 0$ such that, for every $\eta \in (0, 1)$, if $\epsilon \le C_1\lambda_{\min}/k$ (so $\lambda_{\max}/\epsilon \ge ek \ge 2e$ and the iterated logarithm below is positive), the number $N$ of power iterations per restart is a positive integer with $N \ge C_2\bigl(\log k + \log\log(\lambda_{\max}/\epsilon)\bigr)$, and the number $L$ of random restarts is a positive integer with $L > e\log_2(k/\eta)$ satisfying, with $\Lambda = \ln(L/\log_2(k/\eta))$, the condition of Theorem 5.1

$$
\sqrt{\frac{\Lambda}{\ln k}}\left(1 - \frac{\ln\Lambda + C_3}{4\Lambda} - \sqrt{\frac{\ln 8}{\Lambda}}\right) \ge 1.02\left(1 + \sqrt{\frac{\ln 4}{\ln k}}\right)
$$

(which the source notes holds for $L = \mathrm{poly}(k)\log(1/\eta)$ with a suitable polynomial; this is an asymptotic remark, not a literal substitute for the inequality, which is the hypothesis used), then calling the robust tensor power method $k$ times, each time on the tensor deflated by the previously found pair, returns with probability at least $1 - \eta$ pairs $(\hat v_j, \hat\lambda_j)_{j \le k}$ such that, for some permutation $\pi$ of $[k]$, $\|v_{\pi(j)} - \hat v_j\| \le 8\epsilon/\lambda_{\pi(j)}$ and $|\lambda_{\pi(j)} - \hat\lambda_j| \le 5\epsilon$ for all $j$, and $\|T - \sum_j\hat\lambda_j\hat v_j^{\otimes 3}\| \le 55\epsilon$. Consequently, for latent variable models whose second and third moments in $\mathbb{R}^n$, $n \ge k$, have the form $M_2 = \sum_iw_i\mu_i\mu_i^{\mathsf T}$, $M_3 = \sum_iw_i\mu_i^{\otimes 3}$ with linearly independent $\mu_1, \ldots, \mu_k$ and positive weights (exchangeable single-topic models, spherical Gaussian mixtures after moment correction, independent component analysis, latent Dirichlet allocation), whitening by a matrix $W \in \mathbb{R}^{n \times k}$ with $W^{\mathsf T}M_2W = I_k$ reduces parameter estimation to this orthogonal decomposition in $\mathbb{R}^k$; the theorem is applied only to the whitened $k$-dimensional tensor, not directly to a tensor in the ambient $\mathbb{R}^n$.

## Expansion

For an orthogonally decomposable tensor, the map $u \mapsto T(I, u, u)/\|T(I, u, u)\|$ has the $v_i$ as attracting fixed points with quadratic convergence. A random start has, with probability $1/\mathrm{poly}(k)$, a gap between its largest and second largest correlations with the $\lambda_iv_i$, and from such a start $N$ iterations converge to within $O(\epsilon/\lambda_i)$ of some $v_i$ despite the perturbation; restarts pick the best candidate, and deflation subtracts $\hat\lambda_i\hat v_i^{\otimes 3}$ and repeats, with an argument that errors do not accumulate across deflation steps. For latent variable models, a whitening matrix $W$ with $W^{\mathsf T}M_2W = I_k$ turns $M_3(W, W, W)$ into $\sum_iw_i^{-1/2}(\sqrt{w_i}W^{\mathsf T}\mu_i)^{\otimes 3}$ with orthonormal factors in $\mathbb{R}^k$, and estimation errors of the empirical moments translate into $\epsilon$.

Key unstated prerequisites needed before this node is ready for formalization:

- Orthogonally decomposable symmetric tensors and the fixed points of the tensor power map.
- Robustness of power iteration with random restarts and deflation under perturbations.
- Whitening by the second moment and the moment structure of the listed latent variable models.

## Depends on

- [Hardness of density estimation for Gaussian mixtures](../../cryptographic-hardness-of-learning/hardness-of-density-estimation-for-gaussian-mixtures.md)

## Proof depends on

- [Hardness of density estimation for Gaussian mixtures](../../cryptographic-hardness-of-learning/hardness-of-density-estimation-for-gaussian-mixtures.md)
- [Spectral algorithm for learning hidden Markov models](spectral-learning-hidden-markov-models.md)

## Sources

- A. Anandkumar, R. Ge, D. Hsu, S. M. Kakade and M. Telgarsky, "Tensor decompositions for learning latent variable models", Journal of Machine Learning Research 15 (2014), 2773–2832, [jmlr.org](https://jmlr.org/papers/v15/anandkumar14b.html) (Theorem 5.1 for the robust tensor power method on $\mathbb{R}^{k \times k \times k}$ with the conditions on $\epsilon$, $N$ and $L$, Algorithm 1 for the method, and the whitening reductions for latent variable models).
