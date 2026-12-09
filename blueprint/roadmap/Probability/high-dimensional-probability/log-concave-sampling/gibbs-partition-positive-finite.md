# Positivity and finiteness of the Gibbs partition function

Let $V:\mathbb R^d\to\mathbb R$ be twice continuously differentiable, with $V(0)=0$, $\nabla V(0)=0$, and $I\preceq\nabla^2 V(x)\preceq 2I$ for every $x$. Its partition function with respect to Euclidean volume satisfies

$$
0 < Z_V := \int_{\mathbb R^d} e^{-V(x)}\,dx < \infty.
$$

To see the role of the Hessian, restrict $V$ to the segment $t\mapsto tx$. The value and first derivative at $t=0$ vanish, and the second derivative lies between $\|x\|^2$ and $2\|x\|^2$. Integrating twice gives $\|x\|^2/2\le V(x)\le\|x\|^2$. Thus $e^{-V(x)}$ lies between two Gaussian weights: the lower one has positive integral and the upper one is integrable.

## Depends on

- [Adaptive value-and-gradient sampling of a normalized Gibbs law](first-order-sampling-model.md)

## Proof depends on

- [Integrable exp neg](integrable-exp-neg.md)

## Sources

- OpenAI, [`Admissible.quadratic_bounds`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/LogConcave/Sampling/ContinuousFirstOrderReply.lean#L105-L130) and [`Admissible.partition_ne_top`, `Admissible.partition_pos`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/LogConcave/Sampling/ContinuousFirstOrderReply.lean#L140-L167).
