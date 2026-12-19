# Diffusion models are minimax optimal distribution estimators

A diffusion model whose score is fitted by empirical denoising score matching over sparse ReLU networks estimates a Besov-smooth density at the minimax rate n^{-s/(2s+d)} in total variation, up to logarithms, and nearly at the minimax rate in Wasserstein-1 for d at least 2.

**Theorem (diffusion models are minimax optimal estimators).** Let $d \ge 1$, $p, q \ge 1$ and $s > d(1/p - 1/2)_+$. Assume (2.4) the density $p_0$ is supported on $[-1, 1]^d$, satisfies $C_f^{-1} \le p_0 \le C_f$ there, and lies in the Besov ball $U(B^s_{p,q}([-1, 1]^d); C)$ of radius $C$; (2.5) the forward noise schedule $\beta_t$ satisfies $0 < \underline\beta \le \beta_t \le \overline\beta$ and is smooth in $t$; and (2.6) $p_0$ is $C^\infty$ with bounded derivatives on the boundary layer $[-1, 1]^d \setminus [-1 + a_0, 1 - a_0]^d$, where $a_0$ is of order $n^{-1/(d + 2s)}$. The score is estimated from $n$ i.i.d. samples by empirical denoising score matching over a class of sparse ReLU networks indexed by time, with the depth, width, sparsity and weight bounds of the source; the forward process runs up to $\overline T = \frac{s \log n}{\underline\beta (d + 2s)}$, the reverse process is stopped at $\underline T = n^{-O(1)}$, and an output with $\|\hat Y\|_\infty \ge 2$ is reset to $0$.

1. (Total variation.) The generated sample $\hat Y = \hat Y_{\overline T - \underline T}$ satisfies

$$
\mathbb{E}\bigl[ \operatorname{TV}(X_0, \hat Y) \bigr] \lesssim n^{-\frac{s}{2s + d}} \log^{\frac{5d + 8s}{2d}} n ,
$$

which matches the minimax lower bound over the Besov ball up to the logarithmic factor.
2. (Wasserstein-1, $d \ge 2$.) The minimax rate over the Besov ball in $W_1$ is at least of order $n^{-(s+1)/(2s+d)}$. For every fixed $\delta > 0$, a score network trained as in the source, with time-dependent network classes, satisfies

$$
\mathbb{E}\bigl[ W_1(X_0, \hat Y) \bigr] \lesssim n^{-\frac{s + 1 - \delta}{d + 2s}} .
$$

The restriction $d \ge 2$ is needed: for $d \ge 2$ the exponent is below $\frac12$, whereas for $d = 1$ it would exceed the parametric exponent $\frac12$, which no estimator can beat on a nondegenerate smooth class.

## Expansion

The proof bounds the total variation of the sampler output by the score-estimation error integrated over time (via Girsanov's theorem), approximates the true score by a ReLU network using a B-spline expansion of the diffused density, with a separate construction near the boundary where $p_t$ is not bounded below, and bounds the estimation error by a covering-number argument; balancing approximation and estimation at each time, with the score blowing up as $t \to 0$, gives the rate. For $W_1$ the error at time $t$ is weighted by the scale of the noise, which allows coarser networks at large times and yields the faster rate. Pages needed: the denoising score-matching identity, the B-spline approximation of diffused Besov densities, the generalization bound for time-dependent network classes, the Girsanov bound, and the Besov minimax lower bounds.

## Depends on

- [Denoising score matching objective](../score-matching-and-tweedie/denoising-score-matching-objective.md)

## Proof depends on

- [Denoising score matching objective](../score-matching-and-tweedie/denoising-score-matching-objective.md)

## Sources

- K. Oko, S. Akiyama and T. Suzuki, *Diffusion models are minimax optimal distribution estimators*, Proceedings of the 40th International Conference on Machine Learning (ICML 2023), PMLR 202, 26517-26582, 2023; numbering of arXiv:2303.01861v1, Assumptions 2.4-2.6, Theorems 5.1 and 5.4 and Proposition 5.3. <https://arxiv.org/abs/2303.01861v1>
