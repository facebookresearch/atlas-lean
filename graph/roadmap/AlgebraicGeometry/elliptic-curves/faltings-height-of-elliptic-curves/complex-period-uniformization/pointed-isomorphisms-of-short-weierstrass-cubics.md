# Pointed isomorphisms of short Weierstrass cubics

Over a field $k$ of characteristic different from $2$ and $3$, let $E(a,b)$ and $E(a',b')$ be nonsingular short Weierstrass cubics with origins at infinity. Every $k$-isomorphism $E(a,b)\to E(a',b')$ preserving the origin has the form

$$
[X:Y:Z]\longmapsto[c^2X:c^3Y:Z],\qquad c\in k^\times,\quad a'=c^4a,\quad b'=c^6b.
$$

Conversely each such $c$ gives a pointed $k$-isomorphism.

## Depends on

- [The short Weierstrass cubic and its point at infinity](../../../algebraic-curves/elliptic-curve-weierstrass.md)

## Proof depends on

- [The isomorphism of projective Weierstrass curves given by a variable change](../../weierstrass-curves/projective-scheme-variable-change-iso.md), for the converse
- [The variable change isomorphism preserves the zero section](../../weierstrass-curves/zero-section-comp-projective-scheme-vari.md)

## Expansion

For the forward direction, identify the bases $1,x$ and $1,x,y$ for the spaces of functions with poles bounded by $2[O]$ and $3[O]$. Track the pullbacks of $x'$ and $y'$ by an arbitrary pointed isomorphism, then compare coefficients in the two equations. Include the cases $a=0$ and $b=0$.

## Sources

- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf#page=55), 2nd ed., World Scientific, 2021, author’s version, Chapter II, Theorem 2.1(b) and its proof, pp. 50–51, with the pole spaces on p. 47. The scalar here acts from the unprimed model to the primed one, as in the theorem statement.
