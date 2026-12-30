# A punctured-disc coordinate outside two tangent closed discs

Remove from the complex plane the two closed discs of radius one centered at $i$ and $-i$. On the remaining domain

$$U=\{z\in\mathbb C:|z-i|>1,\ |z+i|>1\},$$

an explicit biholomorphism onto $\{u\in\mathbb C:0<|u|<1\}$, together with its inverse, is

$$F(z)=\frac{e^{\pi/z}-1}{e^{\pi/z}+1},\qquad F^{-1}(u)=\frac{\pi}{\operatorname{Log}((1+u)/(1-u))}.$$

Here $\operatorname{Log}$ is the principal logarithm. The source is a subset of the plane, not the sphere: the omitted target point $0$ would correspond to $z=\infty$.

## Depends on

- [Closed Disc](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md): the tangency point $0$ belongs to both deleted discs.
- [Open unit disc](unit-disk.md) and [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md): the target omits only the center, and both the map and its inverse must be holomorphic.
- [Principal logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm.md): the convention for $\operatorname{Log}$, with $\operatorname{Arg}$ in $(-\pi,\pi]$.
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the exponential in $e^{\pi/z}$.

## Proof depends on

- [Inverse of a Möbius transformation](../../mobius-transformations/inverse-of-a-mobius-transformation.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Inversion maps the complement of two tangent closed discs onto a punctured strip](inversion-of-the-complement-of-two-tangent-closed-discs.md): the first step, $z\mapsto1/z$, and its inverse.
- [The scaled exponential maps a horizontal strip bijectively onto the right half-plane](exponential-of-a-horizontal-strip-onto-the-right-half-plane.md): the second step, $w\mapsto e^{\pi w}$ (half-width $a=\tfrac12$), and its inverse $\operatorname{Log}(v)/\pi$.
- [A Möbius map from the unit disk onto the upper half-plane](../bij-on-cayley-ball-upper-half-plane.md): the third step: $T(u)=-i\,\phi(-u)=(1+u)/(1-u)$ maps the unit disc bijectively onto the right half-plane, and its Möbius inverse $(v-1)/(v+1)$ sends $1$ to $0$.
- [Derivative of an integer power over a normed field](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-an-integer-power.md): $t\mapsto t^{-1}$ is holomorphic off $0$, for $1/z$, the quotients and $\pi/\operatorname{Log}$.
- [Product rule for holomorphic functions](../../../calculus-in-normed-spaces/frechet-derivatives/product-rule-holomorphic.md): for the quotients $(v-1)(v+1)^{-1}$ and $(1+u)(1-u)^{-1}$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): composes the holomorphic steps of $F$ and of $F^{-1}$.
- [The linear part is the derivative](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/the-linear-part-is-the-derivative.md): the affine maps $v\pm1$, $1\pm u$ and $w\mapsto\pi w$ are holomorphic.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): $|z-i|$, $|z+i|$ and $|u|$ are continuous, so the domain and the punctured disc are preimages of open sets.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): a finite intersection of open sets is open.

## Expansion

- Check the setting against Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*, v1.10 (November 5, 2026), §2.2, Exercise 2.2.18, printed p. 37.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=37), v1.10 (November 5, 2026), §2.2, Exercise 2.2.18, printed p. 37, for the setting: the domain left after removing from the plane the closed discs of radius one centered at $i$ and $-i$, and the punctured unit disc as target. The main result is derived here.
