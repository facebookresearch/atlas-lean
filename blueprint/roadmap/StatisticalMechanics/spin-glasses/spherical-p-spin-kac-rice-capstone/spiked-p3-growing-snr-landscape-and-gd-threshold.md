# Growing-SNR curvature threshold and gradient-descent recovery in spiked 3-tensors

In spiked Gaussian $p$-tensor PCA ($p \ge 3$), Ben Arous–Gheissari–Jagannath proved that Riemannian gradient flow and Langevin dynamics recover the spike in $O(1)$ time from uniform starts when $\lambda_N = N^\alpha$ with $\alpha > (p-2)/2$, while Gibbs initializations stall below $(p-2)/2$.

Consider the rank-one spiked Gaussian $p$-tensor landscape $f(\sigma) = \lambda_N \langle \sigma, u\rangle^p + (2N)^{-1/2} \langle \mathbf{W}, \sigma^{\otimes p}\rangle$ on $S^{N-1}(1)$ for $p \ge 3$, where the signal-to-noise ratio scales polynomially as $\lambda_N = N^\alpha$ ($\alpha \in \mathbb{R}$). Run spherical overdamped Langevin dynamics or deterministic Riemannian gradient flow

$$
d\sigma_t = \nabla_{\mathbb{S}} f(\sigma_t)\, dt + \sqrt{\frac{2}{\beta N}}\, dB_t^{\mathbb{S}}
$$

($\beta = \infty$ being gradient flow). At a uniform random starting point $\sigma_0 \sim \operatorname{Unif}(S^{N-1}(1))$, the initial overlap has scale $|m_0| = |\langle \sigma_0, u\rangle| = \Theta(N^{-1/2})$, so the radial signal gradient $\lambda_N p m_0^{p-1} = \Theta(\lambda_N N^{-(p-1)/2})$ balances the random noise gradient $\Theta(N^{-1/2})$ precisely at the critical exponent $\alpha_c(p) = (p - 2)/2$ (at $p = 3$, $\lambda_N \asymp \sqrt{N}$).

**Theorem (Ben Arous–Gheissari–Jagannath, 2020, §2, Theorems 2.1 and 2.10).** For every integer $p \ge 3$:

1. (Order-one-time recovery above $\alpha > (p - 2)/2$ from uniform start.) Whenever $\lambda_N = N^\alpha$ with $\alpha > (p - 2)/2$ (in particular $\lambda_N = N^\alpha$ with $\alpha > 1/2$ for $p = 3$), for any $\beta \in (0, \infty]$ (including deterministic Riemannian gradient flow $\beta = \infty$), initialized uniformly on the upper hemisphere of $S^{N-1}(1)$ (positive initial overlap, or up to sign for even $p$), the dynamics escapes the equatorial band and achieves strong recovery ($\langle \sigma_T, u\rangle \ge 1 - \varepsilon$) in $O(1)$ time with probability tending to $1$ as $N \to \infty$ (Theorem 2.1).

2. (Stretched-exponential trapping below $\alpha < (p - 2)/2$ for Gibbs initializations.) Conversely, when $\lambda_N = N^\alpha$ with $\alpha < (p - 2)/2$, for any finite $\beta \in (0, \infty)$ and the Gibbs initialization $\pi_{0, \beta}^{+}$ of the noise-only Hamiltonian on the upper hemisphere (§2.3, Eq. (2.10)), Langevin dynamics requires at least stretched-exponential time in $N$ to attain macroscopic correlation with $u$ (§2.4, Theorem 2.10). (Extending the lower bound to uniform random initializations is explicitly formulated as a conjecture in Ben Arous–Gheissari–Jagannath, 2020.)

This dynamical curvature threshold $\lambda_N \asymp N^{(p-2)/2}$ sits strictly above both the $O(1)$ statistical/Kac–Rice informative-cap threshold $\lambda_c(p)$ and the $\lambda_N \asymp N^{(p-2)/4}$ spectral / low-degree polynomial threshold.

## Depends on

- [Spiked Gaussian tensor model and maximum-likelihood landscape](../kac-rice-and-random-landscapes/spiked-tensor-model-and-mle-landscape.md): spiked Gaussian $p$-tensor landscape $f(\sigma)$ on $S^{N-1}(1)$
- [Equatorial vanishing obstruction for degree-p rank-one spikes (p >= 3)](spiked-p3-equatorial-band-obstruction.md): equatorial vanishing of $\nabla_{\mathbb{S}}(\lambda m^p)$ forcing scale $\lambda_N N^{-(p-1)/2}$ at $m = \Theta(N^{-1/2})$
- [Informative-cap trivialization of the spiked 3-spin landscape above lambda_c(3)](spiked-p3-informative-cap-trivialization.md): contrast with the $O(1)$ informative-cap threshold $\lambda_c(3) = \sqrt{2/3}$

## Proof depends on

- [Riemannian gradient and Hessian on the sphere](../kac-rice-and-random-landscapes/riemannian-gradient-and-hessian-on-the-sphere.md): Itô formula for the latitude $m_t = \langle \sigma_t, u\rangle$ under spherical Langevin dynamics
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): high-probability bounds on the operator norm of the random tensor gradient and Hessian along the trajectory

## Background

- [Low-degree hardness of tensor principal component analysis](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/tensor-pca-low-degree-hardness.md): low-degree polynomial algorithmic threshold $\lambda \asymp N^{(p-2)/4}$ for spiked tensor PCA

## Expansion

Break into: (1) high-probability uniform bounds on the spherical noise gradient $\langle u, \nabla_{\mathbb{S}} H_N(\sigma)\rangle$ and Lipschitz constant of $H_N$ across the equatorial band $|m| \le \varepsilon$ via Dudley / Borell–TIS concentration; (2) comparison ODE for the latitude $m_t = \langle \sigma_t, u\rangle$ under gradient flow / Langevin dynamics proving $O(1)$-time escape from $|m_0| \asymp N^{-1/2}$ to $m_t \ge 1 - \delta$ when $\lambda_N = N^\alpha$ with $\alpha > (p-2)/2$; (3) equilibrium-measure / hitting-time trapping estimate for Gibbs initializations $\pi_{0,\beta}^+$ when $\alpha < (p-2)/2$ showing stretched-exponential hitting times.

## Sources

- G. Ben Arous, R. Gheissari, and A. Jagannath, "Algorithmic thresholds for tensor PCA", *The Annals of Probability* 48 (2020), 2052–2087, §2 (Theorems 2.1 and 2.10), [doi:10.1214/19-AOP1415](https://doi.org/10.1214/19-AOP1415).
- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, §1, [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
