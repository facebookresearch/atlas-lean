# Directional derivatives of saddle values on compact sets

Let $X$ and $Y$ be compact topological spaces and $f : X \times Y \times [0,1] \to \mathbb{R}$ continuous, with derivative $f_t$ in $t$ existing everywhere and continuous on $X \times Y \times [0,1]$, and suppose $f$ has a saddle point at every $t \in [0,1]$. With $X^*(t)$, $Y^*(t)$ and the saddle value $V(t)$ as in [saddle sets and the saddle value](saddle-sets-and-the-saddle-value.md), $V$ has one-sided derivatives

$$V'(t+) = \max_{x \in X^*(t)} \min_{y \in Y^*(t)} f_t(x,y,t) = \min_{y \in Y^*(t)} \max_{x \in X^*(t)} f_t(x,y,t) \quad (t < 1),$$

$$V'(t-) = \min_{x \in X^*(t)} \max_{y \in Y^*(t)} f_t(x,y,t) = \max_{y \in Y^*(t)} \min_{x \in X^*(t)} f_t(x,y,t) \quad (t > 0).$$

## Proof sketch

For $t > t_0$ the saddle inequalities and the mean value theorem give $f_t(x^*(t_0), y^*(t), s') \le (V(t) - V(t_0))/(t - t_0)$ $\le f_t(x^*(t), y^*(t_0), s'')$ for some $s', s'' \in [t_0, t]$, for every selection. Berge's maximum theorem and the upper hemicontinuity of the saddle-set correspondence bound the limits below by $\min_{Y^*} \max_{X^*} f_t$ and above by $\max_{X^*} \min_{Y^*} f_t$ at $t_0$; since $\max\min \le \min\max$ always, both equal the one-sided derivative.

The proof uses forms of Berge's maximum theorem and the upper hemicontinuity of the saddle-set correspondence, external prerequisites.

## Depends on

- [Saddle sets and the saddle value](saddle-sets-and-the-saddle-value.md)
- [Saddle point on a product of sets](saddle-point-on-a-product-of-sets.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Mean value theorem for real functions](../mean-value-theorem.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.4, Theorem 5 with its proof (pp. 596–597).
