# Edwards sums with distinct $u$-coordinates and the chord formula

When the images of two Edwards points on the Montgomery curve have distinct $u$-coordinates, the image of their Edwards sum is their chord sum.

**Theorem.** Let $k$, $c$, $d$, $e$, the Edwards curve $C$, the Montgomery curve $E$ and the point map $\psi:C(k)\to E(k)$ be as in [Points of an Edwards curve on the associated Montgomery curve](edwards-points-on-the-montgomery-curve.md). Let $(x_1,y_1),(x_2,y_2)$ be points of $C$ over $k$ with $dx_1x_2y_1y_2\ne\pm1$ and let $(x_3,y_3)$ be their Edwards sum, as in [the neutral element and negatives under the point map](edwards-neutral-element-and-negatives.md). Assume $x_1$, $x_2$ and $x_3$ are nonzero, write $\psi(x_i,y_i)=(u_i,v_i)$, and assume $u_1\ne u_2$. Then, with

$$
\lambda=\frac{v_2-v_1}{u_2-u_1},\qquad r_3=\frac1e\lambda^2-\Bigl(\frac4e-2\Bigr)-u_1-u_2,\qquad s_3=\lambda(u_1-r_3)-v_1,
$$

one has $u_3=r_3$ and $v_3=s_3$. By [the Weierstrass form of a Montgomery curve](montgomery-curve-weierstrass-form-and-group-law.md), with $A=4/e-2$ and $B=1/e$, this says $\psi(x_3,y_3)=\psi(x_1,y_1)+\psi(x_2,y_2)$ in $E(k)$.

## Depends on

- [Twisted Edwards addition law](../twisted-edwards-addition-law.md)
- [Points of an Edwards curve on the associated Montgomery curve](edwards-points-on-the-montgomery-curve.md)
- [The Weierstrass form of a Montgomery curve and its group law](montgomery-curve-weierstrass-form-and-group-law.md)
- [The twisted Edwards addition law preserves the curve](../edwards-addition-law-preserves-the-curve.md), for $(x_3,y_3)\in C(k)$

## Proof depends on

None.

## Sources

- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>, proof of Theorem 3.2, the case $u_2\ne u_1$ (p. 8, last paragraph before the conclusion); the source records the identity as a calculation in its reference [8].
