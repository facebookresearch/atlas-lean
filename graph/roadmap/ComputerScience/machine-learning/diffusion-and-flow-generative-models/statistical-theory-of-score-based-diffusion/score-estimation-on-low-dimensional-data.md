# Score estimation and distribution recovery on low-dimensional subspaces

When data lie on an unknown d-dimensional subspace of R^D, the score splits into an on-subspace part and an explicit orthogonal part, and score networks trained by denoising score matching recover the subspace and, after alignment, the latent law at rates depending on d.

**Theorem (score estimation on low-dimensional subspaces).** Assume (1) $x = A z$ with $A \in \mathbb{R}^{D \times d}$ having orthonormal columns and $z \in \mathbb{R}^d$ with density $p_z$; (2) $p_z > 0$ is twice continuously differentiable with sub-Gaussian tails as in the source; (3) the on-support score $s_\parallel(z, t)$ is $\beta$-Lipschitz in $z$ for all $t \in [0, T]$. For the Ornstein–Uhlenbeck forward process with $h(t) = 1 - e^{-t}$, the score of the diffused law $p_t$ decomposes as

$$
\nabla \log p_t(x) = A \, \nabla \log p^{\mathrm{LD}}_t(A^\top x) - \frac{1}{h(t)} \bigl( I_D - A A^\top \bigr) x ,
$$

where $p^{\mathrm{LD}}_t$ is the diffused latent density. Let $\hat s_{V, \theta}$ be trained by empirical denoising score matching on $n$ samples over the source's network class, which has this structure with a learned matrix $V \in \mathbb{R}^{D \times d}$, early stopping time $t_0 > 0$ and terminal time $T$, and let $\delta(n) = d \log\log n / \log n$. With probability at least $1 - 1/n$:

1. the time-averaged score error satisfies

$$
\frac{1}{T - t_0} \int_{t_0}^{T} \bigl\| \hat s_{V,\theta}(\cdot, t) - \nabla \log p_t(\cdot) \bigr\|_{L^2(P_t)}^2 \, dt = \widetilde O\Bigl( \frac{1}{t_0} \Bigl( n^{-\frac{2 - 2\delta(n)}{d + 5}} + D \, n^{-\frac{d + 3}{d + 5}} \Bigr) \log^3 n \Bigr),
$$

where $\widetilde O$ hides factors depending on $\beta$, $\log D$, $d$ and $\log t_0$, so the bound requires $t_0$ fixed or slowly decreasing;
2. with $T = \Theta(\log n)$ and $t_0 = O(\min\{c_0, 1/\beta\})$, where $c_0 = \lambda_{\min}(\mathbb{E}_{P_z}[z z^\top])$, the subspace is recovered: $\|V V^\top - A A^\top\|_F^2 = \widetilde O\bigl( c_0^{-1} n^{-\frac{2 - 2\delta(n)}{d+5}} \log^{7/2} n \bigr)$;
3. if moreover $\operatorname{KL}(P_z \| N(0, I_d)) < \infty$ and the discretization step is $\eta \le d_0 n^{-(2 - 2\delta(n))/(d+5)}$, there is an orthogonal $U \in \mathbb{R}^{d \times d}$ such that the pushforward $(V U)^\top_\sharp \hat P^{\mathrm{dis}}_{t_0}$ of the generated law satisfies $\operatorname{TV}\bigl( P^{\mathrm{LD}}_{t_0}, (V U)^\top_\sharp \hat P^{\mathrm{dis}}_{t_0} \bigr) = \widetilde O\bigl( \sqrt{1/(c_0 t_0)} \, n^{-\frac{1 - \delta(n)}{d+5}} \log^2 n \bigr)$, while the early-stopping bias is $W_2(P^{\mathrm{LD}}_{t_0}, P_z) = O(\sqrt{d t_0})$;
4. the orthogonal component $(I - V V^\top)_\sharp$ of the continuous-time generated law is a centred Gaussian whose covariance is bounded by $c \, t_0 I$ for a constant $c$.

The rotation $U$ is necessary because a subspace projector does not determine an orientation of a latent basis, and the comparison in item 3 is with the smoothed latent law $P^{\mathrm{LD}}_{t_0}$; reaching $P_z$ itself adds the $W_2$ bias.

## Expansion

The decomposition follows by writing the forward marginal as the product of the diffused latent law on the subspace and a centred Gaussian of variance $h(t)$ in the orthogonal complement. The network class mirrors this structure, so its approximation error depends only on $d$; the estimation error is bounded by a covering argument whose complexity is driven by $d$, with the $1/t_0$ factor from the blow-up of the orthogonal score near time zero. Subspace recovery follows from the orthogonal part of the learned score, and the distribution bound from a Girsanov comparison in latent coordinates after aligning the learned basis. Pages needed: the score decomposition for subspace data, the structured network class and its approximation bound, the generalization bound for denoising score matching, the subspace perturbation bound, and the latent Girsanov comparison.

## Depends on

- [Wasserstein convergence of diffusion models under the manifold hypothesis](../diffusion-convergence-theory/score-based-diffusion-manifold-adaptation.md)

## Proof depends on

- [Wasserstein convergence of diffusion models under the manifold hypothesis](../diffusion-convergence-theory/score-based-diffusion-manifold-adaptation.md)

## Sources

- M. Chen, K. Huang, T. Zhao and M. Wang, *Score approximation, estimation and distribution recovery of diffusion models on low-dimensional data*, Proceedings of the 40th International Conference on Machine Learning (ICML 2023), PMLR 202, 4672-4712, 2023; numbering of arXiv:2302.07194v1, Lemma 1 and Theorems 2 and 3. <https://arxiv.org/abs/2302.07194v1>
