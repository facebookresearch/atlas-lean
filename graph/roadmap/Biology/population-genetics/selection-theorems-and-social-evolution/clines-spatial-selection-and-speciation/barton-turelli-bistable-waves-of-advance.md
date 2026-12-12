# Barton–Turelli spatial waves of advance with bistable dynamics

Underdominance, cytoplasmic incompatibility and Allee effects give bistable reaction–diffusion dynamics in which a local introduction spreads only if it is large enough; Barton and Turelli characterized the threshold by the critical bubble, a stationary solution that separates spreading from collapse in the order sense.

Let $\sigma > 0$ and let $p(x,t) \in [0,1]$ solve $\partial_tp = \frac{\sigma^2}{2}\partial_x^2p + f(p)$ on $\mathbb{R}$, with initial data bounded and uniformly continuous, where $f \in C^1$, $f(0) = f(\hat p) = f(1) = 0$ for some $0 < \hat p < 1$, $f < 0$ on $(0, \hat p)$, $f > 0$ on $(\hat p, 1)$, $f'(0) < 0$ and $F(1) > 0$ with $F(p) = \int_0^pf$; let $p_0 \in (\hat p, 1)$ satisfy $F(p_0) = 0$.

**Theorem (Barton and Turelli, 2011).** Under the hypotheses above, the critical bubble $\hat P$, the even stationary solution with $\hat P(0) = p_0$ and $\hat P(\pm\infty) = 0$, is given by

$$
\frac{\sigma^2}{4}\,\hat P'(x)^2 + F\big(\hat P(x)\big) = 0,
$$

and by the parabolic comparison principle in this class of initial data: if $\hat P(\cdot - x_0) \le p(\cdot, 0) \le 1$ with $p(\cdot, 0) \not\equiv \hat P(\cdot - x_0)$, then $p \to 1$ locally uniformly; if $0 \le p(\cdot, 0) \le \hat P(\cdot - x_0)$ with $p(\cdot, 0) \not\equiv \hat P(\cdot - x_0)$, then $p \to 0$ uniformly. Initial data not comparable with any translate of $\hat P$ are not classified by this criterion.

## Depends on

None.

## Proof depends on

- [Weak maximum principle for second-order uniformly parabolic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/weak-maximum-principle-for-parabolic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bistable reaction–diffusion equation with positive diffusion and its first integral.
2. Construction of the critical bubble.
3. Comparison arguments giving spreading above and collapse below the bubble.

## Sources

- [N. H. Barton and M. Turelli, *Spatial waves of advance with bistable dynamics: cytoplasmic and genetic analogues of Allee effects*, Amer. Natur. 178 (2011), E48–E75](https://doi.org/10.1086/661246)
