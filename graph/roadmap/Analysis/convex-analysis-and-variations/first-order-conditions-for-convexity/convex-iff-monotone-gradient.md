# Convexity is monotonicity of the gradient

Let $s \subseteq \mathbb{R}^n$ be open and convex and $f$ differentiable on $s$. Then $f$ is convex on $s$ if and only if its gradient is monotone: $(\nabla f(x) - \nabla f(y))^{\mathsf T}(x - y) \ge 0$ for all $x, y \in s$.

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, <https://web.stanford.edu/~boyd/cvxbook/>, Exercise 3.11 (gradients of differentiable convex functions are monotone)
