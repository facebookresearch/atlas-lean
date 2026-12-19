# Moving a unique finite fixed point to infinity

Let $T$ be a Möbius transformation of $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$ whose only fixed point is $p\in\mathbb C$. Define the Möbius change of coordinates $H$ by

$$
H(z)=\frac{1}{z-p}\quad(z\in\mathbb C,\ z\ne p),\qquad H(p)=\infty,\qquad H(\infty)=0.
$$

Then $H\circ T\circ H^{-1}$ has exactly one fixed point, namely $\infty$.

## Depends on

- [Extended complex plane](../../../mobius-transformations/extended-complex-plane.md)
- [Linear fractional and Möbius transformations](../../../mobius-transformations/linear-fractional-transformation.md)
- [Composition of Möbius transformations](../../../mobius-transformations/composition-of-mobius-transformations.md)

## Proof depends on

- [A Möbius transformation is a bijection of the extended complex plane](../../../mobius-transformations/mobius-transformation-of-the-extended-plane.md): the extended-plane action with $(a,b,c,d)=(0,1,1,-p)$ gives the specified quotient off $p$, sends the pole $p$ to $\infty$ and sends $\infty$ to $0$.

## Sources

- Michael P. Hitchman, [*Geometry with an Introduction to Cosmic Topology*](https://mphitchman.com/geometry/frontmatter.html), 2018 edition, compiled October 2020, [§3.5, paragraph after Example 3.5.11 beginning with the finite fixed point](https://mphitchman.com/geometry/section3-5.html#p-601) (the coordinate change and the unique fixed point of the conjugate).
