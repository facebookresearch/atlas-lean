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

## Expansion

A good expansion links:

- the inversion $z\mapsto1/z$ maps $U$ bijectively onto the punctured strip $\{w:|\operatorname{Im}w|<\tfrac12\}\setminus\{0\}$ (no page yet);
- the map $w\mapsto e^{\pi w}$ is a bijection of that strip onto the right half-plane $\{\operatorname{Re}v>0\}$, with inverse $v\mapsto\operatorname{Log}(v)/\pi$ (no page yet);
- the Möbius map $v\mapsto(v-1)/(v+1)$ is a bijection of the right half-plane onto the open unit disc, sending $1$ to $0$ (no page yet);
- [Inverse of a Möbius transformation](../../mobius-transformations/inverse-of-a-mobius-transformation.md), for the inverses of the two Möbius steps;
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md) and [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md), for the holomorphy of $F$ and $F^{-1}$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=37), v1.10 (November 5, 2026), §2.2, Exercise 2.2.18, printed p. 37, for the setting: the domain left after removing from the plane the closed discs of radius one centered at $i$ and $-i$, and the punctured unit disc as target. The main result is derived here.
