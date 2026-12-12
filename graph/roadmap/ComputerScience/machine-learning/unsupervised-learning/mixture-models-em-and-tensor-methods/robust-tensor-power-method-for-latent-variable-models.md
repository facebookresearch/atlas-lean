# Robust tensor power method for latent variable models

If a latent variable model's whitened third-moment tensor has an orthogonal decomposition, the robust tensor power method with restarts, refinement and deflation recovers its components with error proportional to the noise.

**Theorem (Anandkumar–Ge–Hsu–Kakade–Telgarsky).** Let $T=\sum_{i=1}^k\lambda_iv_i^{\otimes3}\in(\mathbb R^k)^{\otimes3}$ with orthonormal $v_1,\dots,v_k$ and $\lambda_i>0$, $\lambda_{\min}=\min_i\lambda_i$, $\lambda_{\max}=\max_i\lambda_i$, and let $\hat T=T+E$ with $E$ symmetric and $\|E\|\le\varepsilon$ in operator norm for some $\varepsilon>0$. Algorithm 1 (robust tensor power method) on input $\tilde T$: for $\tau=1,\dots,L$, draw $\theta_0^{(\tau)}$ uniformly from the unit sphere, afresh and independently of all earlier draws, and run $N$ power iterations $\theta\mapsto\tilde T(I,\theta,\theta)/\|\tilde T(I,\theta,\theta)\|$; let $\tau^*$ maximize $\tilde T(\theta_N^{(\tau)},\theta_N^{(\tau)},\theta_N^{(\tau)})$; run $N$ further power iterations from $\theta_N^{(\tau^*)}$ to obtain $\hat\theta$, set $\hat\lambda=\tilde T(\hat\theta,\hat\theta,\hat\theta)$, and return $(\hat\theta,\hat\lambda)$ and the deflated tensor $\tilde T-\hat\lambda\hat\theta^{\otimes3}$. There are universal constants $C_1,C_2,C_3>0$ such that, for $\eta\in(0,1)$, if

$$
\varepsilon\le C_1\frac{\lambda_{\min}}{k},\qquad N\ge C_2\Big(\log k+\log\log\frac{\lambda_{\max}}{\varepsilon}\Big),
$$

and $L$ satisfies the source's condition (8), which holds with $L=\operatorname{poly}(k)\log(2/\eta)$, then calling Algorithm 1 $k$ times with deflation yields, with probability at least $1-\eta$, a permutation $\pi$ with

$$
\|v_{\pi(j)}-\hat v_j\|\le\frac{8\varepsilon}{\lambda_{\pi(j)}},\qquad|\lambda_{\pi(j)}-\hat\lambda_j|\le5\varepsilon\qquad(1\le j\le k),
$$

and $\|T-\sum_j\hat\lambda_j\hat v_j^{\otimes3}\|\le55\varepsilon$. Applied to whitened moment tensors, under the nondegeneracy conditions of the source (linearly independent component parameters and positive weights, so that whitening is defined, and for hidden Markov models also a transition matrix of full rank), this gives consistent estimators for spherical Gaussian mixtures, latent Dirichlet allocation and hidden Markov models.

## Expansion

Show in the noiseless case that the power map converges quadratically to some $v_i$ from almost every start. Under noise, prove a perturbation analysis of a single power iteration, show that a random start has a large enough gap with probability bounded below by an inverse polynomial in $k$, so $\operatorname{poly}(k)\log(2/\eta)$ restarts suffice, and use the refinement iterations to reach accuracy $O(\varepsilon/\lambda_i)$. Control error propagation through deflation without accumulation. Construct the whitened moment tensors for each model under its nondegeneracy conditions.

## Depends on

- [Kruskal's theorem](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/kruskal-theorem.md)

## Proof depends on

- [Kruskal's theorem](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/kruskal-theorem.md)

## Sources

- A. Anandkumar, R. Ge, D. Hsu, S. M. Kakade and M. Telgarsky, *Tensor decompositions for learning latent variable models*, Journal of Machine Learning Research 15 (2014), Algorithm 1, Theorem 5.1 and Section 3 (moment tensors of the models). [https://jmlr.org/papers/v15/anandkumar14b.html](https://jmlr.org/papers/v15/anandkumar14b.html)
