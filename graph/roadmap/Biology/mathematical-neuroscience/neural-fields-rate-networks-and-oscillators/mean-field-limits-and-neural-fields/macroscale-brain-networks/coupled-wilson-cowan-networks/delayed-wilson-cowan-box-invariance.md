# Global solutions of the delayed Wilson–Cowan connectome stay in the unit box

Consider the [delayed Wilson–Cowan connectome](wilson-cowan-connectome-with-conduction-delays.md) with
$N$ regions, delays $\tau_{kj} > 0$ and gain functions $S_E, S_I \colon \mathbb{R} \to [0, 1]$ that are
globally Lipschitz.

For every history $\varphi \in C([-\tau_{\max}, 0], \mathbb{R}^{2N})$ there is exactly one solution
$(E, I)$ on $[-\tau_{\max}, \infty)$ with this history. If $\varphi(0) \in [0, 1]^{2N}$, then
$(E(t), I(t)) \in [0, 1]^{2N}$ for every $t \ge 0$; the values of $\varphi$ at negative times are not
restricted.

Without delays the same box is invariant by
[Forward box invariance and global well-posedness of coupled Wilson–Cowan networks](coupled-wilson-cowan-box-invariance-and-global-existence.md).

## Expansion

- Formalize the statement. The case of time-dependent inputs is left aside.

## Depends on

- [Wilson–Cowan connectome with conduction delays](wilson-cowan-connectome-with-conduction-delays.md)

## Proof depends on

- [Global existence for delay differential equations with discrete delays](../../../../../../Analysis/ordinary-differential-equations/delay-differential-equations/exists-is-delay-solution.md), on $E=\mathbb R^{2N}$ with the supremum norm and the delays $\tau_{kj}$ indexed by the pairs $(k,j)$, for a solution with right derivatives at every $t\ge0$.
- [Uniqueness for delay differential equations with discrete delays](../../../../../../Analysis/ordinary-differential-equations/delay-differential-equations/eq-on.md), for two solutions with the same history.
- [Nonnegativity for `u' = c u + A` with `A ≥ 0`](../../../../../../Analysis/ordinary-differential-equations/delay-differential-equations/nonneg-of-has-deriv-within-at-eq-mul-add.md), with constant $c$ and a continuous forcing $A$, applied to each coordinate and to one minus each coordinate.
- [Constancy from a zero right derivative](../../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/constancy-from-a-zero-right-derivative.md) and [Derivative of an interval integral at the upper endpoint](../../../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for a continuous function with a continuous right derivative being differentiable at interior times.
- The forcing $g(t)=f(y(t),(y(t-\tau_{kj}))_{(k,j)})$ is defined and continuous on all of $\mathbb R$, as the solution $y$ given by the existence theorem is continuous on $\mathbb R$; the integral derivative theorem gives a two-sided derivative of $\int_0^tg$ at every $t$, which restricts to the right derivative at $t\ge0$ (Mathlib, `HasDerivAt.hasDerivWithinAt`). No derivative of the history at negative times is used.
- Each coordinate is bounded by the supremum norm (Mathlib, `norm_le_pi_norm`), a right derivative in $\mathbb R^{2N}$ is the vector of the right derivatives of the coordinates (Mathlib, `hasDerivWithinAt_pi`), and $1-E_k$, $1-I_k$ have the negated right derivatives (Mathlib, `HasDerivWithinAt.const_sub`).
- Compositions and finite sums of Lipschitz maps are Lipschitz, with the constants multiplying and adding, $\mathbb R^{2N}$ with the supremum norm is complete, and a continuous function on an interval is interval integrable there (plain text).

## Sources

- The result is derived here for the equations of the linked definition page.
