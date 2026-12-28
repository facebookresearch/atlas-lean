# Projective coordinates of a Möbius image at a finite input

Let $a,b,c,d\in\mathbb C$ satisfy $ad-bc\ne 0$. Let $f$ be the [Möbius transformation of the extended complex plane](mobius-transformation-of-the-extended-plane.md) given at finite points $z$ with $cz+d\ne 0$ by $f(z)=(az+b)/(cz+d)$.

Write $[u:v]$ for the class of a nonzero pair $(u,v)\in\mathbb C^2$ up to nonzero complex scaling. Use the [identification](extended-plane-to-projective-line-bijection.md) $\Psi$ of $\mathbb C\cup\{\infty\}$ with the complex projective line that sends $t\in\mathbb C$ to $[t:1]$ and $\infty$ to $[1:0]$.

For every $z\in\mathbb C$,

$$
\Psi(f(z))=[az+b:cz+d].
$$

This includes the pole: if $cz+d=0$, the displayed point is $[1:0]$.

## Depends on

- [Extended complex plane](extended-complex-plane.md)
- [Linear fractional and Möbius transformations](linear-fractional-transformation.md)
- [A Möbius transformation is a bijection of the extended complex plane](mobius-transformation-of-the-extended-plane.md)
- [Bijection from the extended complex plane to the complex projective line](extended-plane-to-projective-line-bijection.md)

## Proof depends on

- [Rescaling a representative does not change the projective point](../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/mk-smul-eq.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=23), version 1.10 (5 November 2026), §1.4, p. 21 (extension of the map), pp. 22–23 (projective coordinates and $\Psi$), and p. 23 (the display for $\Psi\circ f$ after Exercise 1.4.5 and the pole case immediately below it).
