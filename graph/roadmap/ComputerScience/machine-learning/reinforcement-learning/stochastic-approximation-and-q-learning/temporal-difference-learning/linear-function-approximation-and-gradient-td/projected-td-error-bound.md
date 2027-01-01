# Approximation error at the projected TD(λ) fixed point

Let $P$ be a stochastic matrix on a finite nonempty state space $S$, $\pi$ a strictly
positive stationary probability vector and $g$ a bounded real transition reward.
For $0\le\gamma<1$ let $J^*$ be the discounted value with one-step reward vector
$\bar g_i=\sum_jP_{ij}g(i,j)$. Fix $0\le\lambda\le1$ and use the
[λ-return operator](lambda-return-resolvent.md) $T^{(\lambda)}$.

Let $\Phi$ have $d\ge0$ linearly independent real columns on $S$. Write
$D=\operatorname{diag}(\pi)$, $\|v\|_D=\sqrt{v^\top Dv}$ and let $\Pi$ be the
[$D$-orthogonal projection](projected-lambda-return-contraction.md) onto the column
space of $\Phi$. There is exactly one $r^*\in\mathbb R^d$ satisfying

$$
\Phi r^*=\Pi T^{(\lambda)}(\Phi r^*).
$$

Its error relative to the best linear approximation satisfies

$$
\|\Phi r^*-J^*\|_D\le
\frac{1-\gamma\lambda}{1-\gamma}\,\|\Pi J^*-J^*\|_D.
$$

At $\lambda=1$ the prediction $\Phi r^*$ is exactly $\Pi J^*$.

## Expansion

The steps of the proof have pages, listed below: the fixed point in value space comes
from Banach's theorem for the projected λ-return, its feature coordinates are unique as
the columns of $\Phi$ are independent, and the error bound estimates the displacement
of the true value $J^*$. No further steps need pages.

## Depends on

- [Discounted value and λ-return](lambda-return-resolvent.md)
- [Projection onto the feature space](projected-lambda-return-contraction.md)

## Proof depends on

- [The λ-return fixes the discounted value](lambda-return-resolvent.md)
- [Contraction of the projected λ-return](projected-lambda-return-contraction.md)
- A finite-dimensional real normed space is complete (Mathlib, `FiniteDimensional.completeSpace`), here $\mathbb R^S$ with the norm $\|\cdot\|_D$, for Banach's theorem
- [Banach's fixed-point theorem: existence](../../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](../../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)
- [Distance to a fixed point from one displacement](../../../../../../Analysis/fixed-point-theory/banach-contraction-principle/distance-to-a-fixed-point-from-one-displacement.md)

## Sources

- Derived here with the [on-policy prediction conventions](README.md#on-policy-prediction).
