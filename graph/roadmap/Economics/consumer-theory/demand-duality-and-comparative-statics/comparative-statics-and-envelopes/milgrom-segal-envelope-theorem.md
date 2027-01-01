# Milgrom-Segal envelope theorem

Let the objective be absolutely continuous in the parameter for every choice, with an integrable bound on its partial derivative, and let the initial value be finite. Then the value of a parametrized maximization problem over an arbitrary choice set is absolutely continuous. If moreover the objective is differentiable in the parameter and a maximizer exists for almost every parameter, the change of the value equals the integral of that partial derivative along any optimal selection.

**Setting.** Let $X$ be any nonempty set and $f:X\times[0,1]\to\mathbb{R}$. Put $V(t)=\sup_{x\in X}f(x,t)$ and $X^*(t)=\{x\in X: f(x,t)=V(t)\}$. Assume $V(0)<\infty$, that $f(x,\cdot)$ is absolutely continuous for every $x$, and that there is an integrable $b:[0,1]\to\mathbb{R}_+$ with $|f_t(x,t)|\le b(t)$ for all $x\in X$ and almost every $t$.

**Theorem (Milgrom and Segal 2002).** $V$ is finite and absolutely continuous on $[0,1]$. If moreover $f(x,\cdot)$ is differentiable for every $x$ and $X^*(t)\ne\emptyset$ for almost every $t$, then for every selection $x^*(t)\in X^*(t)$, defined for almost every $t$,

$$
V(t)=V(0)+\int_0^t f_t\left(x^*(s),s\right)ds,\qquad t\in[0,1].
$$

At any interior $t\in(0,1)$ and $x^*\in X^*(t)$ for which both $V$ and $f(x^*,\cdot)$ are differentiable at $t$, $V'(t)=f_t(x^*,t)$. At an endpoint this can fail for one-sided derivatives: for the two objectives $0$ and $t$ on $[0,1]$, the first is optimal at $t=0$ with derivative $0$, while $V(t)=t$.

**Remark.** The pages of [Envelope theorems for arbitrary choice sets](../../../../Analysis/real-functions/differential-calculus/envelope-theorems-for-arbitrary-choice-sets/README.md) treat the integral formula and the pointwise comparison for a value function that is assumed finite; here finiteness follows from $V(0)<\infty$.

## Expansion

- For $t'<t''$, $|f(x,t'')-f(x,t')|\le\int_{t'}^{t''}b$ for every $x$, so $|V(t'')-V(t')|\le\int_{t'}^{t''}b$, giving finiteness and absolute continuity.
- At an interior point $t$ where $V$ and $f(x^*,\cdot)$ are differentiable, $V(s)-f(x^*,s)\ge 0$ with equality at $s=t$, so the derivative of this difference vanishes: $V'(t)=f_t(x^*,t)$.
- $V$ is differentiable almost everywhere, and the fundamental theorem of calculus for absolutely continuous functions gives the integral formula.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Milgrom and Segal (2002), Envelope Theorems for Arbitrary Choice Sets, Econometrica 70, 583–601](https://doi.org/10.1111/1468-0262.00296)
