# Path-integral formula for equilibrium utility with multidimensional types

Let the agent's type space $\Theta \subseteq \mathbb{R}^k$ be open and smoothly connected: any $a, b \in \Theta$ are joined by a continuously differentiable path $\tau : [0,1] \to \Theta$ with $\tau(0) = a$ and $\tau(1) = b$. Let $g : Y \times \Theta \to \mathbb{R}$ be Fréchet (totally) differentiable in $\theta$ for every outcome, with gradient $g_\theta(x,\theta)$. Let a mechanism with menu $X \subseteq Y$, with $g_\theta$ bounded on $X \times \Theta$, give equilibrium utility $V(\theta) = \sup_{x \in X} g(x,\theta)$ and implement $x^* : \Theta \to Y$, that is, $g(x^*(\theta),\theta) = V(\theta)$ with $x^*(\theta) \in X$ for every $\theta$. Then for every continuously differentiable path $\tau$ in $\Theta$ from $a$ to $b$,

$$V(b) - V(a) = \int_0^1 g_\theta\big(x^*(\tau(s)), \tau(s)\big) \cdot \tau'(s)\,ds,$$

so $V$ is determined by the vector field $\theta \mapsto g_\theta(x^*(\theta),\theta)$ up to an additive constant. Openness of $\Theta$ is assumed here so that differentiability in $\theta$ is defined; the gradient bound is on the menu, as in the source.

## Proof sketch

For a path $\tau$, the one-dimensional problem $f(x,t) = g(x,\tau(t))$ on the menu $X$ has, by the chain rule ([HasFDerivAt.comp_hasDerivAt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Comp.lean#L375 "HasFDerivAt.comp_hasDerivAt")), $f_t(x,t) = g_\theta(x,\tau(t)) \cdot \tau'(t)$, bounded by $\sup_{X \times \Theta}|g_\theta| \cdot \max|\tau'|$, so each $f(x,\cdot)$ with $x \in X$ is Lipschitz, hence absolutely continuous; implementation makes the optimal sets nonempty, and the integral envelope formula on the menu gives the formula along the path.

## Depends on

- [Value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Integral envelope formula under an integrable bound](integral-envelope-formula-under-an-integrable-bound.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.1, the paragraph on multidimensional type spaces after Corollary 1 (p. 590).
