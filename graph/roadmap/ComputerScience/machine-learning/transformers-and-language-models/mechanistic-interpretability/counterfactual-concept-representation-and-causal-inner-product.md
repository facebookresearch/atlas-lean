# Linear concept representations and the causal inner product

In a softmax language model with embedding and unembedding maps into $\mathbb{R}^d$, a binary concept has unembedding and embedding representations given by cones of counterfactual differences, and a causal inner product is one under which the unembedding representations of causally separable concepts are orthogonal.

Let $\mathcal{V}$ be a finite vocabulary with $|\mathcal{V}| \ge 2$, let $d \ge 1$, and consider a softmax next-token model with context embedding $\lambda : \mathcal{X} \to \mathbb{R}^d$ and unembedding map $\gamma : \mathcal{V} \to \mathbb{R}^d$ giving $\Pr(Y = y \mid x) \propto \exp(\langle \lambda(x), \gamma(y) \rangle)$. Assume the centered unembedding covariance $\operatorname{Cov}(\gamma)$ (under the uniform measure on $\mathcal{V}$) is symmetric positive definite.

1. **Unembedding and embedding concept directions (Park, Choe, and Veitch, ICML 2024, Definitions 2.1 and 2.3).** For a binary concept variable $W \in \{0, 1\}$ with counterfactual token pair $(Y(0), Y(1))$, a nonzero vector $\bar{\gamma}_W \in \mathbb{R}^d$ is an **unembedding representation** of $W$ if $\gamma(Y(1)) - \gamma(Y(0)) \in \operatorname{Cone}(\bar{\gamma}_W)$ almost surely (positive scalar multiple). A nonzero vector $\bar{\lambda}_W \in \mathbb{R}^d$ is an **embedding representation** of $W$ if for every pair of contexts $x_0, x_1 \in \mathcal{X}$ with $\Pr(W = 1 \mid x_1) > \Pr(W = 1 \mid x_0)$ and $\Pr(Z \mid W, x_1) = \Pr(Z \mid W, x_0)$ for each concept $Z$ causally separable with $W$ (meaning every joint assignment $(w, z) \in \{0, 1\}^2$ is realizable, Section 2.1), $\lambda(x_1) - \lambda(x_0) \in \operatorname{Cone}(\bar{\lambda}_W)$.

2. **Causal inner product (Definition 3.1).** An inner product $\langle \cdot, \cdot \rangle_C$ on $\mathbb{R}^d$ is a **causal inner product** if $\langle \bar{\gamma}_W, \bar{\gamma}_Z \rangle_C = 0$ for every pair of causally separable binary concepts $W, Z$; under the whitening assumptions of Theorem 3.4, an explicit realization is

$$
\langle u, v \rangle_C = u^\top \operatorname{Cov}(\gamma)^{-1} v, \qquad u, v \in \mathbb{R}^d.
$$

## Depends on

- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Markovian structural causal model](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/scm.md)

## Proof depends on

- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Markovian structural causal model](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/scm.md)

## Sources

- K. Park, Y. J. Choe, and V. Veitch, *The linear representation hypothesis and the geometry of large language models*, Proceedings of the 41st International Conference on Machine Learning (ICML 2024), PMLR 235, 39643–39666, Definitions 2.1, 2.3, 3.1 and Theorem 3.4. <https://proceedings.mlr.press/v235/park24c.html>
