# An elliptic curve is birational to an Edwards curve iff it has a point of order 4

An elliptic curve $E$ over a field $k$ of characteristic not $2$ is birationally equivalent over $k$ to an Edwards curve $x^2+y^2=1+dx^2y^2$ if and only if $E(k)$ has an element of order $4$.

**Theorem.** Let $k$ be a field with $\operatorname{char}k\ne2$ and $E$ an elliptic curve over $k$. Then $E(k)$ has an element of order $4$ if and only if $E$ is birationally equivalent over $k$ to an Edwards curve $E_{1,d}:x^2+y^2=1+dx^2y^2$ for some $d\in k\setminus\{0,1\}$. Explicitly, if $(u_4,v_4)$ has order $4$ and $E$ is written as $v^2=u^3+(v_4^2/u_4^2-2u_4)u^2+u_4^2u$ (so that $[2]\,(u_4,v_4)=(0,0)$), then with $d=1-4u_4^3/v_4^2$ the maps

$$
(u,v)\mapsto\left(\frac{v_4u}{u_4v},\ \frac{u-u_4}{u+u_4}\right),\qquad (x,y)\mapsto\left(\frac{u_4(1+y)}{1-y},\ \frac{v_4(1+y)}{(1-y)x}\right)
$$

are inverse birational equivalences between $E$ and $E_{1,d}$.

## Depends on

- [Twisted Edwards curve](twisted-edwards-curve.md)

## Proof depends on

- [Normal form for an elliptic curve with a point of order four](points-of-order-four-and-edwards-curves-proof/points-of-order-four-normal-form.md)
- [Coefficients of the normal form from a point of order four](points-of-order-four-and-edwards-curves-proof/coefficients-from-a-point-of-order-four.md)
- [Rational maps between the normal form and an Edwards curve](points-of-order-four-and-edwards-curves-proof/maps-between-the-normal-form-and-the-edwards-curve.md)
- [A point of order four on an Edwards curve](points-of-order-four-and-edwards-curves-proof/order-four-point-on-an-edwards-curve.md)
- [A birational map of elliptic curves gives a group isomorphism after a translation](points-of-order-four-and-edwards-curves-proof/birational-maps-of-elliptic-curves-and-the-group-law.md)
- [The Edwards addition law is the group law of an elliptic curve](edwards-addition-agrees-with-the-weierstrass-group-law.md)
- [Variable changes give additive equivalences of points](../weierstrass-curves/variable-change-add-equiv.md)

## Expansion

If $E(k)$ has a point of order $4$, the [normal form](points-of-order-four-and-edwards-curves-proof/points-of-order-four-normal-form.md) and the [coefficients it forces](points-of-order-four-and-edwards-curves-proof/coefficients-from-a-point-of-order-four.md) give the displayed equation and $d\notin\{0,1\}$, and the [explicit maps](points-of-order-four-and-edwards-curves-proof/maps-between-the-normal-form-and-the-edwards-curve.md) are mutually inverse away from finitely many points, so they are inverse birational equivalences. Conversely, if $E$ is birationally equivalent over $k$ to $E_{1,d}$, then $E_{1,d}$ is birationally equivalent to the elliptic curve of [the Edwards group-law theorem](edwards-addition-agrees-with-the-weierstrass-group-law.md) (with $c=1$), whose group law corresponds to the Edwards law, under which [$(1,0)$ has order $4$](points-of-order-four-and-edwards-curves-proof/order-four-point-on-an-edwards-curve.md). A [birational map of elliptic curves composed with a translation is a group isomorphism](points-of-order-four-and-edwards-curves-proof/birational-maps-of-elliptic-curves-and-the-group-law.md), so $E(k)$ has a point of order $4$. Twisted Edwards curves cover more: every elliptic curve with three rational points of order $2$ is $2$-isogenous to a twisted Edwards curve (Bernstein et al., Theorem 5.1).

## Sources

- D. J. Bernstein, P. Birkner, M. Joye, T. Lange and C. Peters, "Twisted Edwards curves", *Progress in Cryptology (AFRICACRYPT 2008)*, LNCS 5023, Springer, 2008, pp. 389–405, doi:10.1007/978-3-540-68164-9_26; numbering from the authors' version of 2008-03-13, <https://cr.yp.to/newelliptic/twisted-20080313.pdf>, Theorem 3.3 with proof, and Theorem 5.1.
- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>, Theorem 2.1.
