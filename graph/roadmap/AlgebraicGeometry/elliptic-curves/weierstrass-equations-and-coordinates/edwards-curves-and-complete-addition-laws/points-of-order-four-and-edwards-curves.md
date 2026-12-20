# An elliptic curve is birational to an Edwards curve iff it has a point of order 4

**Theorem.** Let $k$ be a field of characteristic different from $2$, and let $E$ be an elliptic curve over $k$ with identity $O$. Then $E$ is birational over $k$ to an Edwards curve

$$
E_{1,d}:\quad x^2+y^2=1+dx^2y^2
$$

for some $d\in k\setminus\{0,1\}$ if and only if there exists $P\in E(k)$ with $[4]P=O$ and $[2]P\ne O$. Here $[n]P$ denotes the sum of $n$ copies of $P$.

## Depends on

- [Twisted Edwards curve](twisted-edwards-curve.md)

## Proof depends on

- [Weierstrass normal form at a point of order four](weierstrass-normal-form-at-order-four.md)
- [Explicit Edwards coordinates from a point of order four](edwards-charts-from-order-four.md)
- [Twisted Edwards addition law](twisted-edwards-addition-law.md)
- [The Edwards addition law is the group law of an elliptic curve](edwards-addition-agrees-with-the-weierstrass-group-law.md)

## Proof

Given $P$ of order $4$, complete the square in a Weierstrass equation for $E$ and translate the first coordinate to put $[2]P$ at $(0,0)$. Write $P=(u_4,v_4)$ in these coordinates. The normal-form lemma gives the coefficients of the cubic in terms of $u_4$ and $v_4$. The explicit Edwards charts then give inverse rational maps over $k$ with parameter $d=1-4u_4^3/v_4^2$, which is neither $0$ nor $1$.

Conversely, a birational map over $k$ induces an isomorphism over $k$ between the smooth projective models. On the Edwards model the origin is $(0,1)$. If the isomorphism sends $O$ to a point $Q$ other than this origin, compose it with translation by $-Q$. The resulting pointed isomorphism is an isomorphism of elliptic curves. In the Edwards addition law, doubling $(1,0)$ gives $(0,-1)$ and doubling $(0,-1)$ gives $(0,1)$; in both doublings the denominators are $1$. Since $(0,-1)\ne(0,1)$ in characteristic different from $2$, $(1,0)$ has exact order $4$. Its preimage is a $k$-rational point of exact order $4$ on $E$.

## Sources

- D. J. Bernstein, P. Birkner, M. Joye, T. Lange, and C. Peters, “Twisted Edwards Curves,” *AFRICACRYPT 2008*, LNCS 5023, pp. 389–405 (2008), <https://cr.yp.to/newelliptic/twisted-20080313.pdf>. Author version: Theorem 3.3 and proof, pp. 5–6; §2, “Review of Edwards Curves,” p. 2, for the affine torsion points.
