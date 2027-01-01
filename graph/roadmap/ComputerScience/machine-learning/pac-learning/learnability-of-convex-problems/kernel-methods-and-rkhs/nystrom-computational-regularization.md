# Nystrom subsampling as computational regularization

Kernel ridge regression restricted to a Nystrom subspace of suitably many uniformly sampled or leverage-sampled centers attains the optimal statistical rate of exact kernel ridge regression, so subsampling acts as computational regularization.

Let the training examples $(x_i, y_i)$, $i \le n$, be i.i.d. from $\rho$. Let $K$ be a measurable kernel with $\sup_xK(x,x) = \kappa^2 < \infty$ and nonzero covariance operator ($\|C\| > 0$), RKHS $\mathcal{H}$, and covariance operator $C : \mathcal{H} \to \mathcal{H}$, $\langle f, Cg\rangle_{\mathcal{H}} = \int f g\,d\rho_X$. For $\lambda > 0$ let $\mathcal{N}(\lambda) = \operatorname{Tr}(C(C + \lambda I)^{-1})$ and $\mathcal{N}_\infty(\lambda) = \sup_x\langle K_x, (C + \lambda I)^{-1}K_x\rangle_{\mathcal{H}}$. Assume: (1) $f_{\mathcal{H}} \in \arg\min_{\mathcal{H}}\mathcal{E}$ exists, $\mathcal{E}(f) = \mathbb{E}(f(X) - Y)^2$; (2) $\mathbb{E}[|Y - f_{\mathcal{H}}(X)|^p \mid X] \le \frac12p!M^{p-2}\sigma^2$ for all $p \ge 2$; (3) $\mathcal{N}(\lambda) \le Q\lambda^{-\gamma}$ with $0 < \gamma \le 1$; (4) $\|C^{-s}f_{\mathcal{H}}\|_{\mathcal{H}} < R$ for some $s \ge 0$ and $1 \le R < \infty$. Put $v = \min(s, 1/2)$ and $p = 1 + 1/(2v + \gamma)$. The leverage scores of the training inputs are $l_i(t) = (K_n(K_n + tnI)^{-1})_{ii}$; scores $\hat l_i$ are $T$-approximate at scale $t_0$ with confidence $\delta$ if with probability at least $1 - \delta$, $T^{-1}l_i(t) \le \hat l_i(t) \le Tl_i(t)$ for all $i$ and all $t \ge t_0$. $\hat f_{\lambda,m}$ is kernel ridge regression restricted to the span of $K(\cdot, \tilde x_j)$ for $m$ centers $\tilde x_j$ drawn with replacement from the inputs, independently given the sample and the scores.

If the training Gram matrix $K_n$ is zero, every exact leverage score vanishes, every fit in the span of the kernel sections at the inputs (including exact kernel ridge regression) is the zero function, and the algorithm returns $\hat f_{\lambda,m} = 0$ without sampling. If $K_n \ne 0$ but the returned approximate scores $\hat l_i(\lambda)$ are not all finite and nonnegative with a positive sum (possible only off the event on which the scores are $T$-approximate, since there $\hat l_i(\lambda) \ge T^{-1}l_i(\lambda)$ and $\sum_il_i(\lambda) > 0$), the algorithm samples its centers uniformly instead; this branch is charged to the confidence allowance $\delta$ of the scores. Otherwise the sampling probabilities below are well defined.

**Theorem (Rudi-Camoriano-Rosasco).** Let $\delta \in (0,1)$, $\lambda = \|C\|n^{-1/(2v+\gamma+1)}$ and

$$
n \ge 1655\kappa^2 + 223\kappa^2\log\frac{6\kappa^2}{\delta} + \Big(\frac{38p}{\|C\|}\log\frac{114\kappa^2p}{\|C\|\delta}\Big)^{p}.
$$

If either (a) the centers are uniform and $m \ge (67 \vee 5\mathcal{N}_\infty(\lambda))\log\frac{12\kappa^2}{\lambda\delta}$, or (b) they are sampled with probabilities $\hat l_i(\lambda)/\sum_j\hat l_j(\lambda)$ from $T$-approximate leverage scores with confidence $\delta$ at a scale $t_0$ satisfying $\frac{19\kappa^2}{n}\log\frac{12n}{\delta} \le t_0 \le \lambda$ (so the scores are certified at the sampled scale $\lambda$), and $m \ge (334 \vee 78T^2\mathcal{N}(\lambda))\log\frac{48n}{\delta}$, then with probability at least $1 - \delta$ in case (a), and at least $1 - 2\delta$ in case (b) (accounting for the confidence of the scores),

$$
\mathcal{E}(\hat f_{\lambda,m}) - \mathcal{E}(f_{\mathcal{H}}) \le q^{2}\,n^{-\frac{2v+1}{2v+\gamma+1}},
$$

where $q$ depends on $R$, $\|C\|$, $\kappa$, $M$, $\sigma$, $Q$, $\gamma$, $s$ and $\delta$, but not on $n$ or $m$. An explicit $q$ has to respect the scaling of the kernel. The value $q = 6R\big(2\|C\| + M\kappa/\sqrt{\|C\|} + \sqrt{Q\sigma^2/\|C\|^{\gamma}}\big)\log\frac{6}{\delta}$ does not: take two equally likely inputs, the kernel $\operatorname{diag}(2c, 2c/\sqrt n)$, a noiseless target equal to half the unit vector of $\mathcal{H}$ at the second input, $s = 0$, $\gamma = Q = R = 1$ and $M = \sigma = c^2$. The excess risk is at least $c/(36\sqrt n)$, but this $q^2$ is of order $c^2$, which is smaller for small $c$.

## Expansion

The excess risk splits into the exact kernel ridge error and the projection error from restricting to the Nystrom subspace, which is controlled through the projection norm $\|(I - P_m)(C + \lambda I)^{1/2}\|$ and the source condition. Matrix concentration shows that the stated numbers of uniform or leverage-sampled centers make the projection preserve the regularized operator up to constants, so the projection error matches the regularization bias, and the usual bias-variance balance at $\lambda = n^{-1/(2v+\gamma+1)}$ gives the rate. A good expansion adds pages for effective dimensions $\mathcal{N}$ and $\mathcal{N}_\infty$, approximate leverage scores and the projection-error lemma.

## Depends on

- [Kernel ridge regression = GBLUP = RR-BLUP](../../../supervised-learning/kernel-ridge-regression-and-gblup/kernel-ridge-fit-eq-mul-vec-ridge-estima.md)
- [Drineas-Mahoney error bound for the Nystrom approximation of Gram matrices](nystrom-approximation-error-bound.md)

## Proof depends on

- [Caponnetto-De Vito optimal rates for regularized least squares](kernel-ridge-regression-optimal-rates.md)
- [Drineas-Mahoney error bound for the Nystrom approximation of Gram matrices](nystrom-approximation-error-bound.md)
- [Dimension-free effective regularization in ridge and kernel ridge regression](../../../supervised-learning/effective-ranks-and-benign-overfitting/proportional-random-features-and-kernel-asymptotics/krr-effective-regularization-equivalent-ridge.md)

## Sources

- Alessandro Rudi, Raffaello Camoriano, Lorenzo Rosasco, *Less is more: Nystrom computational regularization*, Advances in Neural Information Processing Systems 28 (NIPS 2015) (2015), Theorem 1 with Definitions 1-2 and Assumptions 1-4. [https://proceedings.neurips.cc/paper_files/paper/2015/hash/03e0704b5690a2dee1861dc3ad3316c9-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2015/hash/03e0704b5690a2dee1861dc3ad3316c9-Abstract.html)
