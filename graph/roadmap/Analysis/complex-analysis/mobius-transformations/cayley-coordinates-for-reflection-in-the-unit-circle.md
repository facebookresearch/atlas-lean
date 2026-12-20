# Cayley coordinates for reflection in the unit circle

Write $\mathbb D=\{z:|z|<1\}$ for the open unit disc, $\overline{\mathbb D}=\{z:|z|\le1\}$ for the closed unit disc and $\partial\mathbb D=\{z:|z|=1\}$ for the unit circle. On the extended complex plane let $J(z)=1/\bar z$, with $J(0)=\infty$ and $J(\infty)=0$. For $|a|=1$ choose the Cayley coordinate, a Möbius map of the extended plane,

$$T_a(z)=i\frac{a+z}{a-z},\qquad T_a^{-1}(w)=a\frac{w-i}{w+i}.$$

In this coordinate $J$ becomes ordinary conjugation: $T_a(J(z))=\overline{T_a(z)}$, with conjugation fixing infinity. The map $T_a$ sends $\partial\mathbb D\setminus\{a\}$ bijectively onto the real axis and $\mathbb D$ bijectively onto the upper half-plane $\{w:\operatorname{Im}w>0\}$.

Let $p$ lie on the unit circle, let $U\subseteq\mathbb C\setminus\{0\}$ be a $J$-invariant open neighborhood of $p$, and suppose $f:U\cap\overline{\mathbb D}\to\mathbb C$ is continuous, holomorphic on $U\cap\mathbb D$, and has modulus one on $U\cap\partial\mathbb D$. Choose $a,b\in\partial\mathbb D$ independently with $a\ne p$ and $b\ne f(p)$. In these coordinates put $G=T_b\circ f\circ T_a^{-1}$ on $T_a(U\cap\overline{\mathbb D})$. For exterior $z$ ($|z|>1$) sufficiently near $p$, undoing real-axis reflection gives $T_b^{-1}(\overline{G(\overline{T_a(z)})})=J(f(J(z)))$. The right-hand side is independent of both chart choices.

## Depends on

- [Linear fractional and Möbius transformations](linear-fractional-transformation.md)
- [Extended complex plane](extended-complex-plane.md)
- [Open unit disc](../geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Closed unit disc in the complex plane](../../../Topology/manifolds-geometric-topology/classification-of-surfaces/closed-unit-disc.md)
- [Upper Half Plane](../../../AlgebraicGeometry/hodge-theory/limiting-hodge-structures/upper-half-plane.md)
- [Real axis](../cauchy-theory/removable-lines-for-holomorphic-functions/real-axis.md)
- [Holomorphic function](../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Inverse of a Möbius transformation](inverse-of-a-mobius-transformation.md)
- [A Möbius transformation is a bijection of the extended complex plane](mobius-transformation-of-the-extended-plane.md)

## Related topics

- [A Möbius map from the unit disk onto the upper half-plane](../geometric-function-theory/bij-on-cayley-ball-upper-half-plane.md): the disc-to-half-plane map there is the choice $a=-1$. Its bijectivity on the disc alone does not identify the two reflection laws.

## Expansion

A good expansion links:

- A page stating that, for $|a|=1$, $\operatorname{Im}T_a(z)=(1-|z|^2)/|a-z|^2$ for $z\ne a$, so that $T_a$ maps $\mathbb D$ onto the upper half-plane and $\partial\mathbb D\setminus\{a\}$ onto the real axis.
- A page stating that $T_a(J(z))=\overline{T_a(z)}$ for every $z$ in the extended plane when $|a|=1$.
- [Images of plane circles and lines under Möbius transformations](mobius-transformations-map-circles-and-lines-to-circles-and-lines.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=222), v1.10 (November 5, 2026), §10.1, p. 222, for the setting: the exterior values $1/\overline{f(1/\bar z)}$ given after Corollary 10.1.4. Example 1.4.1, p. 24, for the Cayley map $C(z)=(z-i)/(z+i)$. The main result is derived here.
