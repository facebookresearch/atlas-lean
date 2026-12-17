# Points of an Edwards curve on the associated Montgomery curve

The map $(x,y)\mapsto\bigl((c+y)/(c-y),\,2c(c+y)/((c-y)x)\bigr)$ for $x\ne0$, completed by $(0,c)\mapsto\infty$ and $(0,-c)\mapsto(0,0)$, sends every $k$-point of $x^2+y^2=c^2(1+dx^2y^2)$ to a $k$-point of the Montgomery curve $(1/e)v^2=u^3+(4/e-2)u^2+u$, $e=1-dc^4$.

**Theorem.** Let $k$ be a field with $\operatorname{char}k\ne2$ and let $c,d\in k$ with $c\ne0$, $d\ne0$ and $dc^4\ne1$; put $e=1-dc^4$. Let $C$ be the Edwards curve $x^2+y^2=c^2(1+dx^2y^2)$ in Bernstein and Lange's normalization (see [Twisted Edwards curve](../twisted-edwards-curve.md); $c=1$ gives $E_{1,d}$), and let $E$ be the [Montgomery curve](../montgomery-curve.md) $(1/e)v^2=u^3+(4/e-2)u^2+u$, that is $M_{A,B}$ with $A=4/e-2$ and $B=1/e$. Let $(x,y)\in k^2$ be a point of $C$.

1. If $x=0$, then $y=c$ or $y=-c$; the points of $C$ with $x=0$ are exactly $(0,c)$ and $(0,-c)$.
2. If $x\ne0$, then $y\ne c$, and $u=(c+y)/(c-y)$ and $v=2c(c+y)/((c-y)x)$ satisfy

    $$
    \frac1e\,v^2=u^3+\Bigl(\frac4e-2\Bigr)u^2+u .
    $$

Hence the point $\psi(x,y)\in E(k)$ attached to $(x,y)$ is well defined, where $E(k)$ consists of the affine solutions over $k$ and the point at infinity $\infty$: $\psi(0,c)=\infty$, $\psi(0,-c)=(0,0)$, and $\psi(x,y)=(u,v)$ with $u,v$ as in 2 when $x\ne0$.

## Depends on

- [Twisted Edwards curve](../twisted-edwards-curve.md)
- [Montgomery curve](../montgomery-curve.md)

## Proof depends on

None.

## Sources

- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>: the definition of the points $P_i$ in Theorem 3.2 and the remark after it that $x_i\ne0$ forces $y_i\ne c$ (p. 6), the first paragraph of the proof of Theorem 3.2 (p. 7), and the calculation in the proof of Theorem 2.1 that it refers to (p. 5).
