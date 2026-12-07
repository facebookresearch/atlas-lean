# Stationary functional connectivity covariance from noisy linear connectome diffusion

Driving linear connectome diffusion with isotropic Gaussian white noise and positive leak damping yields a unique stationary functional covariance matrix that shares the structural Laplacian eigenbasis with eigenvalues strictly decreasing in structural spatial frequency.

**Theorem.** Let $\mathcal{L} = U\Lambda U^\top$ ($\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$, $0 = \lambda_1 \le \dots \le \lambda_N$) be the normalized connectome Laplacian, and consider the $N$-region linear Ornstein–Uhlenbeck connectome SDE with leak $\alpha > 0$, coupling $\beta > 0$, and isotropic Gaussian white-noise strength $\sigma > 0$:

$$
dx(t) = -(\alpha I_N + \beta\mathcal{L})\, x(t)\, dt + \sigma\, dW(t).
$$

1. Because $A = \alpha I_N + \beta\mathcal{L}$ is symmetric strictly positive definite ($\alpha + \beta\lambda_k \ge \alpha > 0$), the process admits a unique stationary centered Gaussian law whose stationary covariance matrix $\Sigma = \operatorname{Cov}(x_\infty)$ solves the continuous Lyapunov equation $A\Sigma + \Sigma A = \sigma^2 I_N$.
2. The unique solution shares the structural eigenbasis $U$ exactly:

    $$
    \Sigma = \frac{\sigma^2}{2}\bigl(\alpha I_N + \beta\mathcal{L}\bigr)^{-1} = \sum_{k=1}^N \frac{\sigma^2}{2(\alpha + \beta\lambda_k)}\, u_k u_k^\top,
    $$

    so low-frequency structural eigenmodes (smaller $\lambda_k$) carry strictly larger stationary functional variance than high-frequency modes.

**Derivation.** Conjugating $A\Sigma + \Sigma A = \sigma^2 I_N$ by the orthogonal matrix $U$ transforms it into $D_A \tilde{\Sigma} + \tilde{\Sigma} D_A = \sigma^2 I_N$ where $D_A = \alpha I_N + \beta\Lambda$. Entrywise, $((D_A)_{jj} + (D_A)_{kk})\tilde{\Sigma}_{jk} = \sigma^2\delta_{jk}$, which uniquely forces $\tilde{\Sigma}_{jk} = 0$ for $j \ne k$ and $\tilde{\Sigma}_{kk} = \sigma^2 / (2(\alpha + \beta\lambda_k))$. Transforming back via $U\tilde{\Sigma}U^\top$ gives the exact structural-to-functional spectral mapping.

## Depends on

- [Eigenmode relaxation of the connectome network diffusion model](connectome-network-diffusion-model.md)

## Proof depends on

- [Eigenmode relaxation of the connectome network diffusion model](connectome-network-diffusion-model.md)

## Sources

- F. Abdelnour, M. Dayan, O. Devinsky, T. Thesen, and A. Raj, "Functional brain connectivity is predictable from anatomic network's Laplacian eigen-structure," *NeuroImage* 172 (2018), 728–739. <https://doi.org/10.1016/j.neuroimage.2018.02.016>
- M. L. Saggio, P. Ritter, and V. K. Jirsa, "Analytical operations relate structural and functional connectivity in the brain," *PLoS One* 11(8) (2016), e0157292. <https://doi.org/10.1371/journal.pone.0157292>
- C. W. Gardiner, *Handbook of Stochastic Methods*, Springer, 1983, Ch. 4, §4.4.6. <https://doi.org/10.1007/978-3-662-02377-8>
