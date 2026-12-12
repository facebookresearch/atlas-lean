# The neutral element and negatives under the point map

On $x^2+y^2=c^2(1+dx^2y^2)$, $(0,c)$ is neutral for the Edwards addition law, a sum equal to $(0,c)$ comes only from $(x,y)$ and $(-x,y)$, and the point map to the Montgomery curve sends $(-x,y)$ to the negative of the image of $(x,y)$.

**Theorem.** Let $k$, $c$, $d$, $e$, the Edwards curve $C$, the Montgomery curve $E$ and the point map $\psi:C(k)\to E(k)$ be as in [Points of an Edwards curve on the associated Montgomery curve](edwards-points-on-the-montgomery-curve.md), and give $E(k)$ the group law of [the Weierstrass form of a Montgomery curve](montgomery-curve-weierstrass-form-and-group-law.md). For points $(x_1,y_1),(x_2,y_2)$ of $C$ over $k$ with $dx_1x_2y_1y_2\ne\pm1$, let $(x_3,y_3)$ be their Edwards sum

$$
x_3=\frac{x_1y_2+y_1x_2}{c(1+dx_1x_2y_1y_2)},\qquad y_3=\frac{y_1y_2-x_1x_2}{c(1-dx_1x_2y_1y_2)} .
$$

1. If $(x_1,y_1)=(0,c)$, then $(x_3,y_3)=(x_2,y_2)$; if $(x_2,y_2)=(0,c)$, then $(x_3,y_3)=(x_1,y_1)$.
2. If $(x_3,y_3)=(0,c)$, then $(x_2,y_2)=(-x_1,y_1)$.
3. For every point $(x,y)$ of $C$ over $k$, the point $(-x,y)$ lies on $C$ and $\psi(-x,y)=-\psi(x,y)$ in $E(k)$.

## Depends on

- [Twisted Edwards addition law](../twisted-edwards-addition-law.md)
- [Points of an Edwards curve on the associated Montgomery curve](edwards-points-on-the-montgomery-curve.md)
- [The Weierstrass form of a Montgomery curve and its group law](montgomery-curve-weierstrass-form-and-group-law.md)

## Proof depends on

None.

## Sources

- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>: the examples after the addition law at the start of Section 3 (neutral element and negatives, p. 6) and the cases $(x_1,y_1)=(0,c)$ and $(x_3,y_3)=(0,c)$ in the proof of Theorem 3.2 (pp. 7–8).
