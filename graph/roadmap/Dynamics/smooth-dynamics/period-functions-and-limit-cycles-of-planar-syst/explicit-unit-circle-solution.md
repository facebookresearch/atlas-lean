# An explicit solution tracing the unit circle

Let $F:\mathbb R^2\to\mathbb R^2$ be given by

$$
F(x,y)=\bigl(y+(x^2+y^2-1)x,\,-x+(x^2+y^2-1)y\bigr).
$$

The curve $\gamma:\mathbb R\to\mathbb R^2$ given by $\gamma(t)=(\sin t,\cos t)$ has image equal to the unit circle. For every $t\in\mathbb R$, its derivative with respect to $t$ satisfies

$$
\gamma'(t)=F(\gamma(t))=(\cos t,-\sin t).
$$

## Depends on

- [Unit circle in the plane](../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md)

## Proof depends on

None.

## Sources

- Jiří Lebl, Notes on Diffy Qs: Differential Equations for Engineers, 6th ed., version 6.12 (2026), §8.4, Example 8.4.2, pp. 374–375, and Example 8.4.5, p. 377. https://www.jirka.org/diffyqs/diffyqs.pdf
