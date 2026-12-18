# Gradient descent avoids strict saddle points almost surely

For a $C^2$ objective with $L$-Lipschitz gradient and constant step size $0 < \alpha < 1/L$, the set of initializations from which gradient descent converges to an isolated strict saddle point has Lebesgue measure zero.

Let $f : \mathbb{R}^d \to \mathbb{R}$ be twice continuously differentiable ($C^2$) with $L$-Lipschitz gradient ($L > 0$), and let $g(x) = x - \alpha \nabla f(x)$ be the gradient descent map with constant step size $0 < \alpha < 1/L$. Let $\mathcal{X}^*$ denote the set of strict saddle points of $f$, and suppose that every point of $\mathcal{X}^*$ is isolated (so $\mathcal{X}^*$ is countable).

Define the stable set of strict saddles by

$$
W_s(\mathcal{X}^*) = \left\{ x_0 \in \mathbb{R}^d : \lim_{k \to \infty} g^{\circ k}(x_0) \in \mathcal{X}^* \right\}.
$$

Then $W_s(\mathcal{X}^*)$ has $d$-dimensional Lebesgue measure zero. Consequently, if $x_0$ is drawn from any distribution absolutely continuous with respect to Lebesgue measure on $\mathbb{R}^d$ and all iterates remain bounded, then with probability $1$ gradient descent does not converge to any strict saddle point.

The step-size restriction $0 < \alpha < 1/L$ ensures that $g$ is a global $C^1$ diffeomorphism of $\mathbb{R}^d$ (since $I - \alpha \nabla^2 f(x) \succ 0$ everywhere), allowing the center-stable manifold theorem to bound the local stable set around each isolated strict saddle inside a manifold of dimension at most $d - 1$, whose countable preimages under $g^{-k}$ remain measure zero.

## Depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Proof depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Sources

- J. D. Lee, M. Simchowitz, M. I. Jordan, and B. Recht, *Gradient descent only converges to minimizers*, Proceedings of the 29th Conference on Learning Theory (COLT 2016), PMLR 49, 1246–1257, Theorem 4, Corollary 9, and Remark 10. <https://proceedings.mlr.press/v49/lee16.html>
