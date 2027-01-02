# Utility maximization in incomplete markets under reasonable asymptotic elasticity

When utility has asymptotic elasticity below one, maximizing expected utility of terminal wealth in a semimartingale market has an optimizer, the primal and dual value functions are conjugate, and optimal wealth is inverse marginal utility of the dual optimizer.

**Setting.** On a filtered probability space with the usual conditions and trivial $\mathcal{F}_0$, let $S$ be an $\mathbb{R}^d$-valued semimartingale on $[0,T]$ with $\mathcal{M}^e_{\mathrm{loc}}(S)\neq\emptyset$ (see [equivalent martingale measures](equivalent-martingale-measure.md)). Let $U:(0,\infty)\to\mathbb{R}$ be strictly increasing, strictly concave and continuously differentiable with $U'(0+)=\infty$ and $U'(\infty)=0$, conjugate $V(y)=\sup_{x>0}(U(x)-xy)$ for $y>0$, and $I=(U')^{-1}$. For zero terminal values put $U(0)=\lim_{x\downarrow0}U(x)$ and $V(0)=\lim_{y\downarrow0}V(y)$, which may be infinite. Let $\mathcal{X}(x)$ be the nonnegative wealth processes $x+H\cdot S$ with $H$ [admissible](admissible-self-financing-strategy.md), and let $\mathcal{Y}(y)$ be the nonnegative processes $Y$ with $Y_0=y$ such that $XY$ is a supermartingale for every $X\in\mathcal{X}(1)$. Define

$$
u(x)=\sup_{X\in\mathcal{X}(x)}E[U(X_T)],\qquad v(y)=\inf_{Y\in\mathcal{Y}(y)}E[V(Y_T)],\qquad AE(U)=\limsup_{x\to\infty}\frac{xU'(x)}{U(x)}.
$$

**Theorem (Kramkov and Schachermayer 1999).** Assume $u(x)<\infty$ for some $x>0$ and $AE(U)<1$. Then $u$ and $v$ are finite on $(0,\infty)$, $u$ is strictly concave and continuously differentiable, $v$ is strictly convex, and

$$
u(x)=\inf_{y>0}\big(v(y)+xy\big),\qquad v(y)=\sup_{x>0}\big(u(x)-xy\big).
$$

For every $x>0$ an optimizer $\hat X\in\mathcal{X}(x)$ exists and is unique; with $\hat y=u'(x)$ the dual optimizer $\hat Y\in\mathcal{Y}(\hat y)$ exists, $\hat X_T=I(\hat Y_T)$, and $\hat X\hat Y$ is a uniformly integrable martingale. If $AE(U)=1$, there is a market with $u$ finite in which the optimizer fails to exist for some $x$.

## Expansion

- Show via optional decomposition that the sets of terminal values of $\mathcal{X}(1)$ and $\mathcal{Y}(1)$, enlarged by domination, are mutual polars in $L^0_+$ (bipolar theorem).
- Prove existence of the dual minimizer by Komlos-type convex compactness and lower semicontinuity; $AE(U)<1$ gives a growth bound on $V$ that makes $v$ finite and differentiable.
- Derive conjugacy by a minimax argument and verify that $I(\hat Y_T)$ lies in the primal set and attains the dual budget with equality.

## Depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)
- [Admissible self-financing trading strategy](admissible-self-financing-strategy.md)

## Proof depends on

- [Optional decomposition of supermartingales](kramkov-optional-decomposition.md)
- [Admissible self-financing trading strategy](admissible-self-financing-strategy.md)

## Sources

- [Kramkov and Schachermayer, The asymptotic elasticity of utility functions and optimal investment in incomplete markets (1999)](https://doi.org/10.1214/aoap/1029962818)
