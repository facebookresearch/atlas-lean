# Envelope theorems for arbitrary choice sets

Let $X$ be any set and $f : X \times [0,1] \to \mathbb{R}$, with [value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md) $V(t) = \sup_{x \in X} f(x,t)$ and optimal choices $X^*(t) = \{x : f(x,t) = V(t)\}$, and assume $V$ is finite. If every $f(x,\cdot)$ is absolutely continuous and differentiable on $[0,1]$, with derivative $f_t(x,t)$ in $t$, and $|f_t(x,t)| \le b(t)$ for an integrable $b : [0,1] \to \mathbb{R}_{\ge 0}$, all $x$ and almost all $t$, then $V$ is absolutely continuous, and whenever $X^*(t) \neq \varnothing$ for almost every $t$, every selection $x^*(t) \in X^*(t)$ satisfies $V(t) = V(0) + \int_0^t f_t(x^*(s),s)\,ds$. No topology, convexity or continuity in the choice variable is used.

## Idea

The choice set serves only as an index set for the family of functions $f(x,\cdot)$, and the value function is their upper envelope. Comparing $V$ with the function $f(x^*,\cdot)$ that touches it at $t$ gives the envelope formula wherever $V$ is differentiable; a uniform integrable bound on the slopes makes $V$ absolutely continuous, so it is the integral of its derivative. Milgrom and Segal apply the integral formula in mechanism design, where the choice set is the menu a mechanism offers and $V$ is an agent's equilibrium utility, to derive payoff equivalence for choice rules that need not be piecewise smooth.

## Statements

- [Integral envelope formula under an integrable bound](integral-envelope-formula-under-an-integrable-bound.md): the main statement.
- [Envelope inequalities at an optimal choice](envelope-inequalities-at-an-optimal-choice.md): the pointwise comparison the integral formula is built from.

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 2 (Theorems 1–3, Examples 1–2 and the remarks on pp. 587 and 589, pp. 585–589), Section 3.1 (Corollaries 1–2, pp. 589–591), Section 3.2 (Corollary 3, pp. 591–592), Section 3.3 (Corollary 4 and Example 3, pp. 592–593) and Section 3.6 (Corollary 6, p. 599).
