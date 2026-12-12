# Translation by the point of order two under the point map

Adding $(0,-c)$ on the Edwards curve $x^2+y^2=c^2(1+dx^2y^2)$ is $(x,y)\mapsto(-x,-y)$, and the point map to the Montgomery curve turns it into adding the point $(0,0)$ of order $2$.

**Theorem.** Let $k$, $c$, $d$, $e$, the Edwards curve $C$, the Montgomery curve $E$ and the point map $\psi:C(k)\to E(k)$ be as in [Points of an Edwards curve on the associated Montgomery curve](edwards-points-on-the-montgomery-curve.md), give $E(k)$ the group law of [the Weierstrass form of a Montgomery curve](montgomery-curve-weierstrass-form-and-group-law.md), and write $(x_1,y_1)+(x_2,y_2)$ for the Edwards sum of points of $C$ over $k$ with $dx_1x_2y_1y_2\ne\pm1$, as in [the neutral element and negatives under the point map](edwards-neutral-element-and-negatives.md).

1. For every point $(x,y)$ of $C$ over $k$, the Edwards sum $(0,-c)+(x,y)$ is defined and equals $(-x,-y)$; in particular $(0,-c)+(0,-c)=(0,c)$, and $(0,0)+(0,0)=\infty$ in $E(k)$.
2. If $x\ne0$ and $\psi(x,y)=(u,v)$, then $u\ne0$ and

    $$
    \psi(-x,-y)=\Bigl(\frac1u,\ -\frac{v}{u^2}\Bigr)=(0,0)+(u,v)\quad\text{in }E(k).
    $$

3. If $x_1\ne0$, $x_2\ne0$, $dx_1x_2y_1y_2\ne\pm1$ and $(x_1,y_1)+(x_2,y_2)=(0,-c)$, then $(x_1,y_1)=(x_2,-y_2)$ and $\psi(x_1,y_1)+\psi(x_2,y_2)=(0,0)$ in $E(k)$.

## Depends on

- [Twisted Edwards addition law](../twisted-edwards-addition-law.md)
- [Points of an Edwards curve on the associated Montgomery curve](edwards-points-on-the-montgomery-curve.md)
- [The Weierstrass form of a Montgomery curve and its group law](montgomery-curve-weierstrass-form-and-group-law.md)

## Proof depends on

- [The neutral element and negatives under the point map](edwards-neutral-element-and-negatives.md)

## Sources

- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>: the examples at the start of Section 3 ($(0,-c)$ has order $2$, p. 6) and, in the proof of Theorem 3.2, the cases $(x_1,y_1)=(0,-c)$ and $(x_3,y_3)=(0,-c)$ (p. 8, second and fourth paragraphs).
