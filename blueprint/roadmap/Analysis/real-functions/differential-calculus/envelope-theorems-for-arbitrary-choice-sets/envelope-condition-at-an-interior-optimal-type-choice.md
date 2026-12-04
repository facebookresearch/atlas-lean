# Envelope condition at an interior optimal choice of type

An agent of type $t \in [0,1]$ has utility $f(x,t)$ over outcomes $x \in Y$. A mechanism with message set $M$ and outcome function $h : M \to Y$ offers the menu $X = h(M) \subseteq Y$; the agent's equilibrium utility is $V(t) = \sup_{x \in X} f(x,t)$, his equilibrium outcomes are $X^*(t) = \{x \in X : f(x,t) = V(t)\}$, and a choice rule $x^* : [0,1] \to Y$ is implemented by the mechanism if $x^*(t) \in X^*(t)$ for every $t$. Suppose a mechanism implements $x^*$ with equilibrium utility $V$, and $t_0 \in (0,1)$ maximizes $V$ over $(0,1)$ (the agent chooses his type, for example as an investment, before participating). If the family $\{f(x,\cdot)\}_{x \in Y}$ is [equidifferentiable](directional-derivatives-of-the-value-function-under-equidifferentiability.md) at every point of $[0,1]$ and $\sup_{x \in Y} |f_t(x,t_0)| < \infty$, then:

1. $V$ is differentiable at $t_0$ and $V'(t_0) = f_t(x^*(t_0), t_0) = 0$;
2. if moreover $t \mapsto f(x^*(t_0), t)$ is concave on $(0,1)$, then $t_0$ also maximizes $f(x^*(t_0), \cdot)$ over $(0,1)$, so the fixed outcome $x^*(t_0)$ sustains the same choice $t_0$.

## Proof sketch

The menu is a subset of $Y$, so the directional-derivative theorem applies at $t_0$. Maximality gives $V'(t_0-) \ge 0 \ge V'(t_0+)$, while the envelope inequalities give $V'(t_0-) \le f_t(x^*(t_0),t_0) \le V'(t_0+)$. For item 2, a concave function with zero derivative at an interior point is maximized there.

## Depends on

- [Integral condition for equilibrium utility in a mechanism](integral-condition-for-equilibrium-utility-in-a-mechanism.md)
- [Directional derivatives of the value function under equidifferentiability](directional-derivatives-of-the-value-function-under-equidifferentiability.md)

## Proof depends on

- [Directional derivatives of the value function under equidifferentiability](directional-derivatives-of-the-value-function-under-equidifferentiability.md)
- [Envelope inequalities at an optimal choice](envelope-inequalities-at-an-optimal-choice.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.1, Corollary 2 with its proof and the following paragraph (p. 591).
