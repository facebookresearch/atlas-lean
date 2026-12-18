# Baird's counterexample: divergence of off-policy TD with linear features

Baird's star counterexample is a seven-state Markov decision problem with linearly independent features in which semi-gradient off-policy temporal-difference learning diverges for every positive step size, while gradient descent on the Bellman residual converges.

**Theorem (divergence of off-policy temporal-difference learning).** Consider the episodic seven-state Markov decision problem in which every state has two actions: the dashed action moves to one of the six upper states $1, \dots, 6$ uniformly at random, and the solid action moves to state $7$. All rewards are zero and the discount is $\gamma = 0.99$, so the true value function of every policy is $v = 0$. The behaviour policy chooses dashed with probability $\frac67$ and solid with probability $\frac17$, so its next-state distribution is uniform over the seven states; the target policy always chooses solid. The linear parameterization $v_w = X w$ with $w \in \mathbb{R}^8$ has

$$
v_w(i) = 2 w_i + w_8 \quad (1 \le i \le 6), \qquad v_w(7) = w_7 + 2 w_8 ,
$$

so the feature matrix $X \in \mathbb{R}^{7 \times 8}$ has rank $7$: the seven feature vectors are linearly independent and every value function, in particular $v = 0$, is representable (by $w = 0$ among others). Consider the expected semi-gradient update with the uniform state weighting and the target policy's expected one-step targets,

$$
w_{k+1} = w_k + \frac{\alpha}{7} \sum_{s=1}^{7} x(s) \bigl( \gamma \, v_{w_k}(7) - v_{w_k}(s) \bigr) = (I + \alpha A) w_k, \qquad A = \frac17 \sum_{s=1}^{7} x(s) \bigl( \gamma x(7) - x(s) \bigr)^\top .
$$

1. The matrix $A$ has a real eigenvalue $\kappa \approx 0.239 > 0$ (on the subspace of weights with $w_1 = \cdots = w_6$, the matrix $7A$ has eigenvalues approximately $1.675$, $0.155$ and $0$). Hence $I + \alpha A$ has the eigenvalue $1 + \alpha\kappa > 1$ for every $\alpha > 0$, and $\|w_k\| \to \infty$ for every $\alpha > 0$ and every $w_0$ with a nonzero component along the corresponding eigenvector, a set whose complement is a proper subspace; this includes $w_0 = (1, 1, 1, 1, 1, 1, 10, 1)$. Sampled semi-gradient off-policy TD(0) with importance weighting diverges on the same example.
2. Gradient descent on the mean squared Bellman residual $J(w) = \frac17 \sum_{s=1}^{7} \bigl( \gamma \, v_w(7) - v_w(s) \bigr)^2$, a convex quadratic with Hessian $\nabla^2 J = \frac27 \sum_s (x(s) - \gamma x(7))(x(s) - \gamma x(7))^\top \succeq 0$, converges for every step size $0 < \alpha < 2 / \lambda_{\max}(\nabla^2 J)$ to a minimizer, which has zero residual because $\min J = J(0) = 0$.

## Expansion

The eigenvalue claim reduces to the three-dimensional invariant subspace $w_1 = \cdots = w_6 = a$, $w_7 = b$, $w_8 = c$, on which $7A$ acts by the matrix with rows $(-4, 2\gamma, 4\gamma - 2)$, $(0, \gamma - 1, 2(\gamma - 1))$ and $(-12, 8\gamma - 2, 16\gamma - 10)$; its characteristic polynomial at $\gamma = 0.99$ is $t^3 - 1.83 t^2 + 0.26 t$, with roots $0$, $0.155$ and $1.675$. Gradient descent on a convex quadratic with step below $2/\lambda_{\max}$ contracts the component orthogonal to the minimizing affine subspace. Pages needed: the seven-state star MDP and its features, the linear form of the expected semi-gradient update, the eigenvalue computation, and convergence of gradient descent on convex quadratics.

## Depends on

- [Discounted TD(0) with sampled rewards and transitions converges](../sampled-discounted-td0-converges.md)

## Proof depends on

- [Discounted TD(0) with sampled rewards and transitions converges](../sampled-discounted-td0-converges.md)

## Sources

- L. Baird, *Residual algorithms: reinforcement learning with function approximation*, Proceedings of the 12th International Conference on Machine Learning (ICML 1995), 30-37, 1995, the star counterexample and residual algorithms. <https://doi.org/10.1016/B978-1-55860-377-6.50013-X>
- R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, MIT Press, second edition, 2018, Section 11.2 (Baird's counterexample, Figure 11.1). [incompleteideas.net](http://incompleteideas.net/book/the-book-2nd.html)
