# Explicit Edwards coordinates from a point of order four

**Lemma.** Let $k$ be a field of characteristic different from $2$, let $E$ be an elliptic curve over $k$ in Weierstrass form, and let $P\in E(k)$ have exact order $4$. Use affine coordinates $(u,v)$ obtained by completing the square and translating the horizontal coordinate so that the double $[2]P$ is at $(0,0)$. Write $P=(u_4,v_4)$ and set $d=1-4u_4^3/v_4^2$. Then $d\notin\{0,1\}$. The maps

$$
(u,v)\longmapsto\left(\frac{v_4u}{u_4v},\frac{u-u_4}{u+u_4}\right),\qquad
(x,y)\longmapsto\left(\frac{u_4(1+y)}{1-y},\frac{v_4(1+y)}{(1-y)x}\right)
$$

are inverse isomorphisms over $k$ between the open subset $v(u+u_4)\ne0$ of the affine Weierstrass model and the open subset $x(1-y)\ne0$ of $E_{1,d}:x^2+y^2=1+dx^2y^2$. In particular, they give a birational equivalence over $k$ and carry $P$ to $(1,0)$.

## Depends on

- [Twisted Edwards curve](twisted-edwards-curve.md)

## Proof depends on

- [Weierstrass normal form at a point of order four](weierstrass-normal-form-at-order-four.md)

## Proof

The normal-form lemma gives $u_4v_4\ne0$ and the equation $v^2=F(u)$, where

$$
F(u)=u\left((u-u_4)^2+\frac{v_4^2}{u_4^2}u\right).
$$

In particular $d\ne1$. If $d=0$, then $v_4^2/u_4^2=4u_4$ and $F(u)=u(u+u_4)^2$, making the cubic singular at $(-u_4,0)$. Thus $d\ne0$.

On the Weierstrass open subset, $v\ne0$ implies $u\ne0$ since $F(0)=0$. The forward formulas give $x\ne0$ and $1-y=2u_4/(u+u_4)\ne0$. Substituting those formulas gives the identity

$$
x^2(1-dy^2)-(1-y^2)=\frac{4uu_4}{(u+u_4)^2v^2}\bigl(F(u)-v^2\bigr).
$$

On the Edwards open subset, $y=-1$ would imply $(1-d)x^2=0$, which is impossible there. Thus the inverse formulas give $v\ne0$ and $u+u_4=2u_4/(1-y)\ne0$. Solving the forward coordinate equations gives exactly the displayed inverse formulas. The factor multiplying $F(u)-v^2$ is nonzero on these charts, so the same identity verifies that the inverse lands on the Weierstrass curve.

The opens contain $P$ and $(1,0)$, respectively. The Weierstrass curve is geometrically integral since it is an elliptic curve. The Edwards equation is geometrically integral as well: as polynomials in $y$, $1-y^2$ and $1-dy^2$ have no common root, and their ratio has a simple zero at $y=1$, so it is not a square in the rational function field in $y$ over an algebraic closure of $k$. The nonempty opens are therefore dense.

## Sources

- D. J. Bernstein, P. Birkner, M. Joye, T. Lange, and C. Peters, “Twisted Edwards Curves,” *AFRICACRYPT 2008*, LNCS 5023, pp. 389–405 (2008), <https://cr.yp.to/newelliptic/twisted-20080313.pdf>. Author version: proof of Theorem 3.3, pp. 5–6, for the parameter, coordinate maps, and exceptional loci.
