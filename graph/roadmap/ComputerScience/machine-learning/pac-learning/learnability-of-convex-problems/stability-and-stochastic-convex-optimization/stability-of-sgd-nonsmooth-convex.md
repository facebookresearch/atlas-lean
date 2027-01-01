# Uniform stability of SGD on nonsmooth convex losses

For convex Lipschitz but nonsmooth losses, $T$ steps of stochastic gradient descent with step size $\eta$ are uniformly stable with parameter of order $L^2(\eta\sqrt{T} + \eta T/n)$, and this is tight.

Let $\mathcal{W} \subseteq \mathbb{R}^d$ be closed and convex, and let $f(\cdot, z)$ be convex and $L$-Lipschitz on all of $\mathbb{R}^d$ for every $z$ (not necessarily smooth), so every subgradient $g \in \partial f(w, z)$ satisfies $\|g\|_2 \le L$. Projected SGD on a sample $S = (z_1, \dots, z_n)$ starts at a fixed $w_1 \in \mathcal{W}$, draws indices $i_1, \dots, i_T$ uniformly with replacement (the same index sequence is used for neighboring samples), and iterates $w_{t+1} = \Pi_{\mathcal{W}}(w_t - \eta g_t)$ with $g_t \in \partial f(w_t, z_{i_t})$ selected by a fixed measurable rule, outputting $\bar w_T = \frac1T\sum_t w_t$.

**Theorem (Bassily-Feldman-Guzman-Talwar).** The algorithm is uniformly stable in expectation over the indices with parameter

$$
\varepsilon_{\mathrm{stab}} = O\Big( L^{2}\Big( \eta\sqrt T + \frac{\eta T}{n} \Big) \Big),
$$

and there are instances, in the regimes described in the source, on which this order is attained. Consequently, when $S$ is drawn i.i.d. from a law with $\mathbb{E}|f(w_1, z)| < \infty$, multi-pass SGD and full-batch gradient descent with suitably tuned step sizes and about $n^2$ steps achieve excess population risk $O(LD/\sqrt n)$ for domain diameter $D$, and the same analysis yields optimal-rate differentially private stochastic convex optimization.

## Expansion

Compare two runs on neighboring samples: each step the distance between iterates grows by at most $2\eta L$ when the differing example is selected and otherwise obeys a nonexpansiveness-up-to-error inequality for subgradient steps, $\|w_t - w_t'\|^2$ increasing by at most $4\eta^2 L^2$ per step even without smoothness; summing gives $\eta L\sqrt{T}$ from the nonsmooth term and $\eta L T/n$ from the selection term. The lower bound uses a piecewise-linear function whose kinks amplify perturbations. A good expansion adds pages for the nonsmooth expansion lemma and the matching lower-bound instance.

## Depends on

- [SGM is uniformly stable](../../../generalization-bounds-and-concentration/algorithmic-stability/is-uniformly-stable-sgm.md)
- [Projected stochastic gradient descent for convex Lipschitz learning problems](../../../supervised-learning/regularized-loss-minimization-and-sgd/projected-sgd-for-convex-lipschitz-learning.md)

## Proof depends on

- [SGM is uniformly stable](../../../generalization-bounds-and-concentration/algorithmic-stability/is-uniformly-stable-sgm.md)
- [Uniform stability implies high-probability generalization](../../../generalization-bounds-and-concentration/algorithmic-stability/uniform-stability-implies-high-probability-generalization.md)

## Sources

- Raef Bassily, Vitaly Feldman, Cristobal Guzman, Kunal Talwar, *Stability of stochastic gradient descent on nonsmooth convex losses*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020) (2020), Theorems 3.2 and 3.3 (upper and lower bounds on uniform stability of SGD for nonsmooth convex losses). [https://proceedings.neurips.cc/paper_files/paper/2020/hash/2e2c4bf7ceaa4712a72dd5ee136dc9a8-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2020/hash/2e2c4bf7ceaa4712a72dd5ee136dc9a8-Abstract.html)
