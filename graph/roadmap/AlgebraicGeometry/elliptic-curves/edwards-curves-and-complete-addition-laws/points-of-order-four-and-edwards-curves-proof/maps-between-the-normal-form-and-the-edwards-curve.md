# Rational maps between the normal form and an Edwards curve

For the normal form $v^2=u^3+(v_4^2/u_4^2-2u_4)u^2+u_4^2u$ and the Edwards curve $x^2+y^2=1+dx^2y^2$ with $d=1-4u_4^3/v_4^2$, the maps $(u,v)\mapsto\bigl(v_4u/(u_4v),\,(u-u_4)/(u+u_4)\bigr)$ and $(x,y)\mapsto\bigl(u_4(1+y)/(1-y),\,v_4(1+y)/((1-y)x)\bigr)$ are inverse bijections between explicit cofinite sets of $k$-points.

**Theorem.** Let $k$ be a field with $\operatorname{char}k\ne2$, let $u_4,v_4\in k$ be nonzero, and put $d=1-4u_4^3/v_4^2$; assume $d\notin\{0,1\}$. Let $E$ be the curve $v^2=u^3+(v_4^2/u_4^2-2u_4)u^2+u_4^2u$ and $C$ the [Edwards curve](../twisted-edwards-curve.md) $x^2+y^2=1+dx^2y^2$ over $k$. Let

$$
U=\{(u,v)\in k^2:\ (u,v)\in E,\ v\ne0,\ u\ne-u_4\},\qquad X=\{(x,y)\in k^2:\ (x,y)\in C,\ x\ne0,\ y\ne1\}.
$$

1. For $(u,v)\in U$, the point $(x,y)=\bigl(v_4u/(u_4v),\,(u-u_4)/(u+u_4)\bigr)$ lies in $X$.
2. For $(x,y)\in X$, the point $(u,v)=\bigl(u_4(1+y)/(1-y),\,v_4(1+y)/((1-y)x)\bigr)$ lies in $U$.
3. The two maps are inverse to each other, so they are bijections $U\to X$ and $X\to U$.

The points of $E$ left out of $U$ are the point at infinity, the points with $v=0$ and the points with $u=-u_4$; the points of $C$ left out of $X$ are $(0,1)$ and $(0,-1)$, the only points of $C$ with $x=0$ or $y=1$.

## Depends on

- [Twisted Edwards curve](../twisted-edwards-curve.md)

## Proof depends on

None.

## Sources

- D. J. Bernstein, P. Birkner, M. Joye, T. Lange and C. Peters, "Twisted Edwards curves", *Progress in Cryptology (AFRICACRYPT 2008)*, LNCS 5023, Springer, 2008, pp. 389–405, doi:10.1007/978-3-540-68164-9_26; numbering from the authors' version of 2008-03-13, <https://cr.yp.to/newelliptic/twisted-20080313.pdf>, proof of Theorem 3.3, pp. 5–6 (the map to the Edwards curve, verified there by a computer-algebra check, its inverse, and the exceptional cases $u_4v=0$, $u=-u_4$ and $y=1$, $x=0$).
