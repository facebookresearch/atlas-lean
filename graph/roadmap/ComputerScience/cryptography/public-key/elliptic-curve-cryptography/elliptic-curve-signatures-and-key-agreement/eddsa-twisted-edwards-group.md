# The twisted Edwards group law for EdDSA

Let $k$ be a field of characteristic different from $2$. Let $a$ be a nonzero square in $k$ and $d$ a nonsquare in $k$. Write $E_{a,d}(k)$ for the pairs $(x,y)\in k^2$ satisfying

$$
ax^2+y^2=1+dx^2y^2.
$$

With twisted Edwards addition, $E_{a,d}(k)$ is a group with identity $(0,1)$ and inverse $(x,y)\mapsto(-x,y)$. For $u\in k$ with $u^2=a$, the following map is a group isomorphism to the Edwards curve with coefficient $d/a$ and its Edwards addition:

$$
E_{a,d}(k)\longrightarrow E_{1,d/a}(k),\qquad (x,y)\longmapsto(ux,y).
$$

## Depends on

- [Twisted Edwards curve](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/edwards-curves-and-complete-addition-laws/twisted-edwards-curve.md)
- [Twisted Edwards addition law](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/edwards-curves-and-complete-addition-laws/twisted-edwards-addition-law.md)

## Proof depends on

- [The twisted Edwards addition law preserves the curve](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/edwards-curves-and-complete-addition-laws/edwards-addition-law-preserves-the-curve.md)
- [The twisted Edwards addition law is complete when $a$ is a square and $d$ is not](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/edwards-curves-and-complete-addition-laws/twisted-edwards-addition-law-is-complete.md)
- [The Edwards addition law is the group law of an elliptic curve](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/edwards-curves-and-complete-addition-laws/edwards-addition-agrees-with-the-weierstrass-group-law.md)

## Sources

- D. J. Bernstein, P. Birkner, M. Joye, T. Lange and C. Peters, *Twisted Edwards curves*, AFRICACRYPT 2008, LNCS 5023, Springer, 2008, pp. 389–405, doi:10.1007/978-3-540-68164-9_26; [authors' version of 2008-03-13](https://cr.yp.to/newelliptic/twisted-20080313.pdf), Section 2, p. 3 (change of coordinates) and Section 6, p. 11 (compatibility with addition and completeness).
- D. J. Bernstein and T. Lange, *Faster addition and doubling on elliptic curves*, ASIACRYPT 2007, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; [authors' version of 2007-09-06](https://cr.yp.to/newelliptic/newelliptic-20070906.pdf), Section 3, p. 6, Theorem 3.2 and the paragraph before Theorem 3.3 (the untwisted group).
