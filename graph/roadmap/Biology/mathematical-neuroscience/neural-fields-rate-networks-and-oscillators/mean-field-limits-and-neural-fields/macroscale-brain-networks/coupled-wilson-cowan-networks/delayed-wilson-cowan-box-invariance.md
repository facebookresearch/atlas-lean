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

A good expansion states the existence and uniqueness of the solution and the invariance of the box as two pages, and adds the
case of time-dependent inputs.

## Depends on

- [Wilson–Cowan connectome with conduction delays](wilson-cowan-connectome-with-conduction-delays.md)

## Proof depends on

- [Global existence for delay differential equations with discrete delays](../../../../../../Analysis/ordinary-differential-equations/delay-differential-equations/exists-is-delay-solution.md)
- [Uniqueness for delay differential equations with discrete delays](../../../../../../Analysis/ordinary-differential-equations/delay-differential-equations/eq-on.md)
- [Nonnegativity for `u' = c u + A` with `A ≥ 0`](../../../../../../Analysis/ordinary-differential-equations/delay-differential-equations/nonneg-of-has-deriv-within-at-eq-mul-add.md),
  for the invariance of the box

## Sources

- The result is derived here for the equations of the linked definition page.
