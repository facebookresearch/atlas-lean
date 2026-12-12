# A disc function with the unit circle as a natural boundary

There exists a holomorphic function $f$ on the open unit disc $D$ that does not extend holomorphically to any domain $V\supsetneq D$. One witness is an infinite Blaschke product whose zeros approach every point of the unit circle.

## Depends on

- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): the initial domain is $D=\{z:|z|<1\}$.
- [Is Plane Domain](../../../not-yet-classified/hayman-problem694-source-formulation/is-plane-domain.md) and [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): an extension must agree on $D$ and be holomorphic on a connected open set strictly containing it.

## Proof depends on

- [Infinite Blaschke products](is-infinite-blaschke-data.md): for each integer $m\ge1$, take $2^m$ equally spaced points $a_{m,j}=(1-4^{-m})\exp(2\pi i j/2^m)$, $0\le j<2^m$. The points are distinct, and their Blaschke sum is $\sum_{m\ge1}2^m4^{-m}=1$. Every point of the circle is a limit of these points: on each circle of radius $1-4^{-m}$ choose a nearest angle. The angular error is at most $\pi/2^m$ and the radii tend to one.
- [Blaschke factors](blaschke-factor.md): use the normalized factors $b_a$ with $b_a(0)=|a|$. Writing $a=ru$ with $|u|=1$ gives $1-b_a(z)=(1-r)(1+\bar u z)/(1-r\bar u z)$. Thus on $|z|\le R<1$ the deviation is bounded by $(1-r)(1+R)/(1-R)$. Also $|b_a(z)|\le1$ on $D$, since $|1-\bar a z|^2-|a-z|^2=(1-|a|^2)(1-|z|^2)>0$.
- [Locally uniform limits of holomorphic functions are holomorphic](../../cauchy-theory/locally-uniform-limit-of-holomorphic.md): multiply the factors in order of increasing $m$. By telescoping, the difference of two partial products is bounded by the sum of the intervening deviations. Their bounds sum on each $|z|\le R$ by the Blaschke sum above. Thus the product converges locally uniformly to a holomorphic $f$, which vanishes at every $a_{m,j}$. It is not identically zero: at zero the first layer contributes $(3/4)^2$, and the remaining product differs from one by at most $\sum_{m\ge2}2^{-m}=1/2$.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): any connected open $V\supsetneq D$ contains a point $\zeta$ of the unit circle; otherwise $D$ would be both open and closed in $V$. The distinct zeros tending to $\zeta$ would be zeros of the extension with a limit point inside $V$. The extension would vanish throughout $V$, contradicting $f(0)\ne0$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=207), v1.10 (November 5, 2026), §8.2. The nonextension assertion is posed as an exercise in Exercise 8.2.13, printed p. 207. The hint suggests zeros whose limit set is the unit circle. The radii, equally spaced zeros and product estimates above give an explicit verification of that hint.
