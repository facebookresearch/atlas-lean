# EdDSA parameters

The generic EdDSA parameters are a tuple $(p,b,e,H,c,n,d,a,B,L,\mathrm{PH})$ with the following data and constraints.

- Let $p$ be an odd prime power and $\mathbb F_p$ the field of size $p$. The integer $b$ satisfies $2^{b-1}>p$, and $e$ encodes field elements injectively as strings of $b-1$ bits.
- The cryptographic hash $H$ takes bit strings to strings of $2b$ bits. The prehash $\mathrm{PH}$ takes a message bit string to a bit string. In PureEdDSA it is the identity.
- The integers $c,n$ satisfy $c\in\{2,3\}$ and $c\le n<b$.
- In $\mathbb F_p$, the coefficient $d$ is a nonsquare and $a$ is a nonzero square. Let $E$ be the group of affine points of the twisted Edwards curve $ax^2+y^2=1+dx^2y^2$ over this field, with twisted Edwards addition. For a nonnegative integer $m$, write $[m]P$ for the sum of $m$ copies of a point $P\in E$, with $[0]P=(0,1)$.
- The base point $B\in E$ is not $(0,1)$. The odd prime $L$ satisfies $[L]B=(0,1)$ and $\#E=2^c L$, where $\#E$ counts the points of $E$. The cofactor is $2^c$.

## Depends on

- [Twisted Edwards curve](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/edwards-curves-and-complete-addition-laws/twisted-edwards-curve.md)
- [Twisted Edwards addition law](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/edwards-curves-and-complete-addition-laws/twisted-edwards-addition-law.md)
- [The twisted Edwards group law for EdDSA](eddsa-twisted-edwards-group.md)

## Proof depends on

None.

## Sources

- S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032, IRTF, 2017, doi:10.17487/RFC8032, Sections 2 and 3, pp. 4–7 (notation, parameters and addition).
