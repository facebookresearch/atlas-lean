# Envelope theorem for jointly concave problems

Let $X$ be a convex subset of a real vector space and $f : X \times [0,1] \to \mathbb{R}$ concave (jointly in $(x,t)$), with [value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md) $V(t) = \sup_{x \in X} f(x,t)$. If $t_0 \in (0,1)$ and some $x^* \in X$ with $f(x^*,t_0) = V(t_0)$ has a derivative $f_t(x^*,t_0)$ in $t$ at $t_0$, then $V$ is differentiable at $t_0$ and $V'(t_0) = f_t(x^*,t_0)$. This generalizes the envelope theorem of Benveniste and Scheinkman (1979).

## Proof sketch

Taking suprema in $f(\lambda x' + (1-\lambda)x'', \lambda t' + (1-\lambda)t'')$ $\ge \lambda f(x',t') + (1-\lambda) f(x'',t'')$ shows $V$ is concave, so on $(0,1)$ it is finite and has one-sided derivatives with $V'(t_0-) \ge V'(t_0+)$; the envelope inequalities give $V'(t_0-) \le f_t(x^*,t_0) \le V'(t_0+)$.

The proof uses the existence of one-sided derivatives of a finite concave function on an open interval, with $V'(t-) \ge V'(t+)$, an external prerequisite.

## Depends on

- [Value function](../../multivariable-calculus/the-smooth-envelope-theorem/value-function.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

- [Envelope inequalities at an optimal choice](envelope-inequalities-at-an-optimal-choice.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.2, Corollary 3 with its proof (pp. 591–592).
