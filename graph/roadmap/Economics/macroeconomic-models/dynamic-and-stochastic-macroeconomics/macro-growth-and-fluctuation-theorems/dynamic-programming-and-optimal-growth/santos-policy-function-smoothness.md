# Santos C1 policy function theorem

In discounted dynamic programs with twice continuously differentiable and strongly concave returns, an interior optimal policy is continuously differentiable and the value function is twice continuously differentiable, which licenses linearization and comparative dynamics of optimal growth.

**Setting.** Let $(X,\Gamma,u,\beta)$ be a reduced-form model with $X\subseteq\mathbb{R}^n$ compact, convex, with nonempty interior, and graph $\Omega$ convex. Assume $\Gamma$ is continuous with nonempty compact values and $u$ is continuous on $\Omega$ and of class $C^2$ on the interior of $\Omega$. The return is $\alpha$-concave: for some $\alpha>0$ the function

$$
(x,y)\mapsto u(x,y)+\tfrac{\alpha}{2}\|y\|^2
$$

is concave on $\Omega$. Then $V$ is concave and the policy is a single-valued continuous function $g$. Assume interiority: $(x,g(x))$ lies in the interior of $\Omega$ for every $x$ in the interior of $X$.

**Theorem (Santos 1991).** Under these hypotheses, $g$ is of class $C^1$ and $V$ is of class $C^2$ on the interior of $X$, with $DV(x)=D_1u(x,g(x))$ and

$$
D_2u(x,g(x))+\beta D_1u\big(g(x),g(g(x))\big)=0.
$$

## Depends on

- [Reduced-form dynamic optimization model](reduced-form-dynamic-optimization-model.md)

## Proof depends on

- [Benveniste-Scheinkman envelope theorem](../../recursive-dynamic-programming/benveniste-scheinkman-envelope-theorem.md)
- [Concavity and monotonicity of the value function](../../recursive-dynamic-programming/concavity-and-monotonicity-of-the-value-function.md)

## Expansion

- Use $\alpha$-concavity to show $V$ is concave and $g$ is locally Lipschitz, and the envelope theorem to obtain $DV(x)=D_1u(x,g(x))$.
- Show $V$ has bounded negative curvature: $V(x)+\frac{\eta}{2}\|x\|^2$ is convex near each interior point for some $\eta$, so $DV$ is Lipschitz and $V$ is twice differentiable almost everywhere.
- Apply the Euler equations along the whole optimal path to difference quotients of $g$, with a second-order quadratic form that is uniformly negative definite in the $y$ direction, to obtain a $C^1$ policy; the implicit function theorem does not apply directly to a value function that is only $C^1$. Hence $DV=D_1u(\cdot,g(\cdot))$ is $C^1$.

## Sources

- [Santos, Smoothness of the policy function in discrete time economic models, Econometrica 59 (1991)](https://doi.org/10.2307/2938371)
