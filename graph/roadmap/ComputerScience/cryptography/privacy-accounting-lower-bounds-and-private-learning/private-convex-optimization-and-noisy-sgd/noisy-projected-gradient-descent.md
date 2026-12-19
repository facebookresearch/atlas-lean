# Privacy and utility of noisy projected gradient descent

Under the assumptions of private ERM (in particular $\mathcal{W}$ nonempty, closed, convex and bounded, of $\ell_2$ diameter $\lVert\mathcal{W}\rVert_2$, so that the projection $\Pi_{\mathcal{W}}$ and an empirical minimizer exist), fix for every $w$ and $z$ a subgradient $g(w, z) \in \partial_w \ell(w, z)$, chosen by a fixed rule independent of the data, with $\lVert g(w, z) \rVert_2 \le L$ (such subgradients exist by $L$-Lipschitzness; for differentiable losses take the gradient), and write the empirical loss as the sum $L(w; S) = \sum_{i=1}^n \ell(w, z_i)$. Bassily, Smith and Thakurta's noisy stochastic gradient descent (Algorithm 1) sets

$$
\sigma^2 = \frac{32 L^2 n^2 \log(n/\delta)\log(1/\delta)}{\varepsilon^2},
$$

starts from any $w_1 \in \mathcal{W}$, and for $t = 1, \dots, n^2 - 1$ picks $z$ uniformly at random from $S$, with replacement, and sets $w_{t+1} = \Pi_{\mathcal{W}}\big(w_t - \eta(t)(n\, g(w_t, z) + b_t)\big)$ with $b_t \sim \mathcal{N}(0, \sigma^2 I_d)$ independent; it outputs $w_{n^2}$. This algorithm is $(\varepsilon,\delta)$-differentially private (Theorem 2.1), and with learning rate $\eta(t) = \lVert\mathcal{W}\rVert_2/\sqrt{t(n^2L^2 + d\sigma^2)}$ its output satisfies

$$
\mathbb{E}\big[L(w_{n^2}; S)\big] - \min_{w \in \mathcal{W}} L(w; S) = O\Big(\frac{L \lVert\mathcal{W}\rVert_2 \log^{3/2}(n/\delta)\sqrt{d\log(1/\delta)}}{\varepsilon}\Big)
$$

(Theorem 2.4, part 1), that is, excess average empirical risk $O\big(L\lVert\mathcal{W}\rVert_2 \log^{3/2}(n/\delta)\sqrt{d\log(1/\delta)}/(\varepsilon n)\big)$. This is a utility upper bound only, not an optimality claim.

## Proof sketch

Privacy: each step releases a gradient of $\ell_2$-sensitivity at most $2Ln$ plus Gaussian noise of variance $\sigma^2$ per coordinate, computed on one uniformly sampled example, so privacy amplification by subsampling and advanced composition over the $n^2$ steps give $(\varepsilon,\delta)$-differential privacy for the stated $\sigma$. Utility: $n\, g(w_t, z) + b_t$ is an unbiased estimate of a subgradient of $L(\cdot; S)$ at $w_t$ with second moment at most $n^2L^2 + d\sigma^2$, and the projected stochastic subgradient bound of Shamir and Zhang (Lemma 2.5 of the source) with $T = n^2$ steps gives the stated excess risk.

## Expansion

- The utility proof needs a page for the expected suboptimality of the last iterate of projected stochastic subgradient descent over a closed convex set of bounded diameter, with step sizes $c/\sqrt t$ and a second-moment bound on the subgradient estimates: O. Shamir and T. Zhang, *Stochastic Gradient Descent for Non-smooth Optimization: Convergence Results and Optimal Averaging Schemes*, ICML 2013, PMLR 28, [proceedings copy](https://proceedings.mlr.press/v28/shamir13.pdf), §2 (assumptions) and Theorem 2, p. 4; it is Lemma 2.5 of the source below. Add that page, link it under `## Proof depends on`, and then drop the `not_ready` mark.

## Depends on

- [Private empirical risk minimization and private stochastic convex optimization](private-erm-and-sco.md)

## Proof depends on

- [Tight privacy amplification by subsampling](../shuffle-model-and-privacy-amplification/privacy-amplification-by-subsampling.md)
- [Advanced composition](../../differential-privacy/differentially-private-pi-advanced.md)
- [Online convex optimization protocol and projected online gradient descent](../../../machine-learning/online-learning-and-boosting/online-convex-optimization-algorithms/online-convex-optimization-and-projected-ogd.md) for the projection step.

## Sources

- R. Bassily, A. Smith, A. Thakurta, "Differentially Private Empirical Risk Minimization: Efficient Algorithms and Tight Error Bounds", FOCS (2014) (not read; unverified). [Author version, arXiv:1405.7085v2](https://arxiv.org/pdf/1405.7085v2), Algorithm 1, Theorems 2.1 and 2.4 and Lemma 2.5; p. 8 for the use of Lemma 2.5 in the proof of Theorem 2.4.
- M. Bun, T. Steinke, "Concentrated Differential Privacy: Simplifications, Extensions, and Lower Bounds", TCC (2016), arXiv:1605.02065 (not read; unverified).
