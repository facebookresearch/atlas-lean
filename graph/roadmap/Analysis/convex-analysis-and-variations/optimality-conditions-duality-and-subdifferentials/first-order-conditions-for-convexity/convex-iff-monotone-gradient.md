# Convexity is monotonicity of the gradient

Let $E$ be a real Hilbert space with inner product $\langle \cdot, \cdot \rangle$, let $s \subseteq E$ be open and convex, and let $f : E \to \mathbb{R}$ be differentiable on $s$, with gradient $\nabla f(x) \in E$ at each $x \in s$ (the vector with $\langle \nabla f(x), v \rangle$ equal to the derivative of $f$ at $x$ in the direction $v$). Then $f$ is convex on $s$ if and only if its gradient is monotone on $s$: $\langle \nabla f(x) - \nabla f(y), x - y \rangle \ge 0$ for all $x, y \in s$.

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, <https://web.stanford.edu/~boyd/cvxbook/>, Exercise 3.11 (gradients of differentiable convex functions are monotone)
