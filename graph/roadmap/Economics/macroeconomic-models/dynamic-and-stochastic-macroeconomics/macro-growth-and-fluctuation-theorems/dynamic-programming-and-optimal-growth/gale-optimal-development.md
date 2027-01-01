# Gale existence of optimal undiscounted programs

In a convex multisector economy without discounting, the golden-rule stock organizes all efficient development: every program that does not lose infinite utility relative to the golden rule converges to it, and an optimal program exists from every stock able to reach it.

**Setting.** Let $\mathcal{T}\subseteq\mathbb{R}^n_+\times\mathbb{R}^n_+$ be a closed convex technology set with free disposal ($(x,y)\in\mathcal{T}$, $x'\ge x$, $0\le y'\le y$ imply $(x',y')\in\mathcal{T}$) and, for each initial stock $x_0$, a uniform bound on the states of all feasible programs starting at $x_0$. Let $u:\mathcal{T}\to\mathbb{R}$ be continuous and strictly concave. A golden-rule stock is $\hat x$ with $(\hat x,\hat x)\in\mathcal{T}$ maximizing $u(x,x)$ over stationary pairs; assume it is unique, write $\hat u=u(\hat x,\hat x)$, and assume there is $(x,y)\in\mathcal{T}$ with $y\gg x$. A program is a sequence with $(x_t,x_{t+1})\in\mathcal{T}$; it is good if

$$
\inf_{T\ge1}\sum_{t=0}^{T-1}\big(u(x_t,x_{t+1})-\hat u\big)>-\infty.
$$

A program $(x^*_t)$ from $x_0$ is optimal if, for every program $(x_t)$ from $x_0$, $\liminf_{T\to\infty}\sum_{t=0}^{T-1}\big(u(x^*_t,x^*_{t+1})-u(x_t,x_{t+1})\big)\ge0$.

**Theorem (Gale 1967).** (i) There is a price vector $\hat p$ with $u(x,y)+\hat p\cdot(y-x)\le\hat u$ for all $(x,y)\in\mathcal{T}$, so partial sums of $u-\hat u$ are bounded above along every program. (ii) Every good program converges to $\hat x$. (iii) If some program from $x_0$ reaches a stock $x'\ge\hat x$ in finitely many periods, a good program from $x_0$ exists, and then an optimal program from $x_0$ exists and is unique.

## Depends on

- [Reduced-form dynamic optimization model](reduced-form-dynamic-optimization-model.md)

## Proof depends on

None.

## Expansion

- Obtain $\hat p$ by separating the convex set of feasible stationary improvements, using the Slater point $y\gg x$.
- Define the value loss $\delta_t=\hat u-u(x_t,x_{t+1})-\hat p\cdot(x_{t+1}-x_t)\ge0$; a program is good iff $\sum_t\delta_t<\infty$, and strict concavity forces $(x_t,x_{t+1})\to(\hat x,\hat x)$ along good programs.
- For (iii), follow the given program to $x'$, dispose down to $\hat x$ and stay there; then minimize total value loss over good programs by compactness and lower semicontinuity, with uniqueness from strict concavity.

## Sources

- [Gale, On optimal development in a multi-sector economy, Review of Economic Studies 34 (1967)](https://doi.org/10.2307/2296567)
