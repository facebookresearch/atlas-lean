# Improved Picard–Lindelöf theorem with an integrated existence time

Let $U \subseteq \mathbb{R}^{n+1}$ be open, let $f : U \to \mathbb{R}^n$ be continuous, and suppose that $f$ is locally Lipschitz continuous in its second argument: for each $t$, the map $x \mapsto f(t, x)$ is locally Lipschitz continuous where it is defined. Write $|\cdot|$ for the Euclidean norm. Fix $(t_0, x_0) \in U$ and $\delta, T > 0$ with $[t_0, t_0 + T] \times \bar B_\delta(x_0) \subseteq U$, where $\bar B_\delta(x_0) = \{x \in \mathbb{R}^n : |x - x_0| \le \delta\}$. For $t \in [t_0, t_0 + T]$ set

$$M(t) = \int_{t_0}^{t} \sup_{x \in \bar B_\delta(x_0)} |f(s, x)| \, ds, \qquad L(t) = \sup_{x \ne y \in \bar B_\delta(x_0)} \frac{|f(t, x) - f(t, y)|}{|x - y|}.$$

The function $M$ is nondecreasing; put $T_0 = \sup\{t \in (0, T] : M(t_0 + t) \le \delta\}$ and suppose that

$$L_1(T_0) = \int_{t_0}^{t_0 + T_0} L(t) \, dt < \infty.$$

For a continuous $y : [t_0, t_0 + T_0] \to \bar B_\delta(x_0)$ let $K(y)(t) = x_0 + \int_{t_0}^{t} f(s, y(s)) \, ds$, and let $K^m(x_0)$ be the $m$-th iterate of $K$ applied to the constant function $x_0$ (the Picard iterates). Then $K^m(x_0)$ converges uniformly on $[t_0, t_0 + T_0]$ to a continuously differentiable $x : [t_0, t_0 + T_0] \to \bar B_\delta(x_0)$, which solves $\dot x(t) = f(t, x(t))$ on $[t_0, t_0 + T_0]$ (with a one-sided derivative at the endpoints) with $x(t_0) = x_0$, represents the unique right-hand local solution at $t_0$ (every other solution with this initial value agrees with $x$ on a right neighborhood of $t_0$), is unique on the stated interval among solutions taking values in $\bar B_\delta(x_0)$, and satisfies, for every $m \ge 0$,

$$\sup_{t_0 \le t \le t_0 + T_0} |x(t) - K^m(x_0)(t)| \le \frac{L_1(T_0)^m}{m!} \, e^{L_1(T_0)} \int_{t_0}^{t_0 + T_0} |f(s, x_0)| \, ds.$$

An analogous statement holds to the left of $t_0$, with $[t_0 - T, t_0]$ in place of $[t_0, t_0 + T]$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Weissinger's fixed-point theorem](weissinger-fixed-point-theorem.md): applied to $K$ on the closed set of continuous functions with values in $\bar B_\delta(x_0)$.
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the exponential bound on the factorial tail in (2.28).

## Related topics

- [Picard iterates converge](picard-iterates-converge.md)
- [Step estimate for Picard iterates](picard-iterates-step-estimate.md)

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §2.3, Theorem 2.5, (2.23)–(2.29), pp. 40–41; the Picard map is (2.13), p. 36. The supremum in the error bound is over the solution interval in (2.27): this translates the proof's interval $[0,T_0]$ to $[t_0,t_0+T_0]$, rather than using the upper endpoint printed in (2.28).
