# Envelope theorems for arbitrary choice sets

Let $X$ be any set and $f : X \times [0,1] \to \mathbb{R}$, with value function $V(t) = \sup_{x \in X} f(x,t)$ and optimal choices $X^*(t) = \{x : f(x,t) = V(t)\}$, and assume $V$ is finite. If every $f(x,\cdot)$ is absolutely continuous and differentiable and $|f_t(x,t)| \le b(t)$ for an integrable $b$, all $x$ and almost all $t$, then $V$ is absolutely continuous, and whenever $X^*(t) \neq \varnothing$ for almost every $t$, every selection $x^*(t) \in X^*(t)$ satisfies $V(t) = V(0) + \int_0^t f_t(x^*(s),s)\,ds$. No topology, convexity or continuity in the choice variable is used.

## Idea

The choice set serves only as an index set for the family of functions $f(x,\cdot)$, and the value function is their upper envelope. Comparing $V$ with the function $f(x^*,\cdot)$ that touches it at $t$ gives the envelope formula wherever $V$ is differentiable; a uniform integrable bound on the slopes makes $V$ absolutely continuous, so it is the integral of its derivative. In mechanism design the choice set is the menu a mechanism offers, $V$ is an agent's equilibrium utility, and the integral formula is the payoff-equivalence step behind revenue equivalence and the Myerson–Satterthwaite theorem, valid for choice rules that need not be piecewise smooth.

## Statements

- [Integral envelope formula under an integrable bound](integral-envelope-formula-under-an-integrable-bound.md): the main statement.
- [Envelope inequalities at an optimal choice](envelope-inequalities-at-an-optimal-choice.md): the pointwise comparison the integral formula is built from.
- [Directional derivatives of the value function under equidifferentiability](directional-derivatives-of-the-value-function-under-equidifferentiability.md): one-sided derivatives everywhere under a uniform differentiability condition.

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296, Section 2 (Theorems 1–3, Examples 1–2) and Section 3.1 (the mechanism-design application described under Idea).
