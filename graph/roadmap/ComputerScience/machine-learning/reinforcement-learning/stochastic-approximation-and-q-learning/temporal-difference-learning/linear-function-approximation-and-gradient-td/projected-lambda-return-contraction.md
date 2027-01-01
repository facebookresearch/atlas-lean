# Contraction of the projected λ-return

Let $P$ be a stochastic matrix on a finite nonempty set $S$, with a strictly positive
stationary probability vector $\pi$. Write $D=\operatorname{diag}(\pi)$ and
$\|v\|_D=\sqrt{v^\top Dv}$. Take a bounded real transition reward, a discount
$0\le\gamma<1$ and $0\le\lambda\le1$, and let $T^{(\lambda)}$ be the
[λ-return operator](lambda-return-resolvent.md).

Let $\Phi$ be a real matrix with rows indexed by $S$ and $d\ge0$ linearly independent
columns. The Gram matrix $\Phi^\top D\Phi$ is invertible, and

$$
\Pi=\Phi(\Phi^\top D\Phi)^{-1}\Phi^\top D
$$

sends every vector to its unique nearest point in $\operatorname{range}(\Phi)$ in the
$D$-norm. With no columns this is the zero map. For all $J,K\in\mathbb R^S$,

$$
\|\Pi T^{(\lambda)}J-\Pi T^{(\lambda)}K\|_D
\le \|T^{(\lambda)}J-T^{(\lambda)}K\|_D
\le \beta\|J-K\|_D,
\qquad \beta=\frac{\gamma(1-\lambda)}{1-\gamma\lambda}<1.
$$

Thus the projected map is constant when $\gamma=0$ or $\lambda=1$.

## Expansion

Separate the weighted normal equations for the nearest point from the bound on the
linear part of the return. The latter needs no reversibility assumption.

## Depends on

- [The λ-return operator](lambda-return-resolvent.md)
- [Stationary norm](stationary-norm-nonexpansiveness.md)
- [Contracting map](../../../../../../Analysis/fixed-point-theory/banach-contraction-principle/contracting-with.md)

## Proof depends on

- [Nonexpansiveness of stochastic powers](stationary-norm-nonexpansiveness.md)
- [Resolvent formula for the λ-return](lambda-return-resolvent.md)
- [Neumann series with row sums below one](../../../../../../Economics/general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)
- [Nonexpansiveness of nearest-point selection](../../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/norm-sub-le-of-is-nearest-point.md)

## Sources

- Derived here with the [on-policy prediction conventions](README.md#on-policy-prediction).
