# Rankine–Hugoniot jump condition across a smooth shock curve

A piecewise $C^1$ function separated by a smooth curve $x = \gamma(t)$ is an integral weak solution of a 1D scalar conservation law if and only if it solves the PDE classically on each side and the shock speed equals the jump ratio of flux to state.

Let $f \in C^1(\mathbb{R})$, let $T > 0$, and let $\gamma \in C^1([0, T])$ divide $Q = \mathbb{R} \times (0, T)$ into $Q_- = \{(x, t) \in Q : x < \gamma(t)\}$ and $Q_+ = \{(x, t) \in Q : x > \gamma(t)\}$. Suppose $u \in L^\infty(Q)$ is $C^1$ up to the boundary on $\overline{Q_-}$ and $\overline{Q_+}$, with one-sided traces $u_\pm(t) = \lim_{x \to \gamma(t)^\pm} u(x, t)$ along the curve. Then $u$ is an integral weak solution of $u_t + f(u)_x = 0$ on $Q$ (with initial trace $u_0(x) = u(x, 0)$) if and only if:

1. $u_t + f(u)_x = 0$ pointwise in $Q_- \cup Q_+$;
2. for every $t \in (0, T)$, the Rankine–Hugoniot jump condition holds:

$$
\dot{\gamma}(t) \bigl(u_+(t) - u_-(t)\bigr) = f\bigl(u_+(t)\bigr) - f\bigl(u_-(t)\bigr).
$$

The proof splits the weak integral over $Q_-$ and $Q_+$, applies the divergence theorem on each side, uses the outward unit normal proportional to $(1, -\dot{\gamma}(t))$ on $\partial Q_-$ and its negative on $\partial Q_+$, and applies the fundamental lemma of the calculus of variations along $\gamma$.

## Expansion

Statement prerequisites:

- [Integral weak solution of a scalar conservation law](weak-solution-of-scalar-conservation-law.md)

Proof prerequisites:

- [Integral weak solution of a scalar conservation law](weak-solution-of-scalar-conservation-law.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 3.4.1, pp. 139–141.
- [P. D. Lax, Hyperbolic systems of conservation laws II, *Comm. Pure Appl. Math.* 10 (1957), 537–566](https://doi.org/10.1002/cpa.3160100406), Section 2, pp. 542–544.
