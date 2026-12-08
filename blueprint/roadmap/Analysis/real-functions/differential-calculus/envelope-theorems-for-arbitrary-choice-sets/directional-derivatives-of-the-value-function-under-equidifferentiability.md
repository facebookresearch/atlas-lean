# Directional derivatives of the value function under equidifferentiability

Let $X$ be an arbitrary set and $f : X \times [0,1] \to \mathbb{R}$, with [value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md) $V(t) = \sup_{x \in X} f(x,t)$ and $X^*(t) = \{x \in X : f(x,t) = V(t)\}$. The family $\{f(x,\cdot)\}_{x \in X}$ is *equidifferentiable* at $t_0 \in [0,1]$ if the difference quotients $(f(x,t') - f(x,t_0))/(t' - t_0)$ converge uniformly in $x \in X$ as $t' \to t_0$ (so each $f_t(x,t_0)$ exists). Suppose the family is equidifferentiable at $t_0$, $\sup_{x \in X} |f_t(x,t_0)| < \infty$, and $X^*(t) \neq \varnothing$ for every $t \in [0,1]$. Then for every selection $x^*(t) \in X^*(t)$:

- if $t_0 < 1$, $V$ has a right derivative at $t_0$ and $V'(t_0+) = \lim_{t \to t_0+} f_t(x^*(t), t_0)$, the limit existing;
- if $t_0 > 0$, $V$ has a left derivative at $t_0$ and $V'(t_0-) = \lim_{t \to t_0-} f_t(x^*(t), t_0)$, the limit existing;
- for $t_0 \in (0,1)$, $V$ is differentiable at $t_0$ if and only if $t \mapsto f_t(x^*(t), t_0)$ is continuous at $t = t_0$.

Differentiability of each $f(x,\cdot)$, even with $|f_t| \le 2$, does not suffice: the family $f(x,t) = t \sin \log t$ for $t > e^{-\pi/2 - 2\pi x}$ and $f(x,t) = -t$ otherwise ($x = 1,2,\dots$) has $V(t) = t\sin\log t$, which has no right derivative at $0$.

## Proof sketch

Equidifferentiability gives $|V(t) - V(t_0)| \le \sup_x |f_t(x,t_0)|\,|t - t_0| + o(|t - t_0|)$, so $V$ is continuous at $t_0$. For $t_0 < t' < t''$, the optimality of $x^*(t')$ at $t'$ and of $x^*(t'')$ at $t''$ sandwiches the difference quotient of $V$ between difference quotients of $f(x^*(t'),\cdot)$ and $f(x^*(t''),\cdot)$; letting $t' \to t_0+$ and then $t'' \to t_0+$, uniform convergence of the quotients forces the limit to exist and equal $V'(t_0+)$. The last claim combines this with the envelope inequalities.

## Depends on

- [Value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Envelope inequalities at an optimal choice](envelope-inequalities-at-an-optimal-choice.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 2, Theorem 3 with its proof (pp. 587–588); the hypothesis used here is equidifferentiability of $\{f(x,\cdot)\}_{x \in X}$ as defined on p. 587; Example 2 (p. 588).
