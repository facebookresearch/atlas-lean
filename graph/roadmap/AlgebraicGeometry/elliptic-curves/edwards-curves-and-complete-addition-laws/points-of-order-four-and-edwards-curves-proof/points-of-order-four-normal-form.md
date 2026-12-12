# Normal form for an elliptic curve with a point of order four

An origin-preserving change of variables puts an elliptic curve with a $k$-point $P$ of order $4$ in the form $v^2=u^3+a_2u^2+a_4u$ with $[2]P=(0,0)$.

**Theorem.** Let $k$ be a field with $\operatorname{char}k\ne2$, let $E$ be an elliptic curve over $k$ given by a Weierstrass equation $s^2+a_1rs+a_3s=r^3+a_2r^2+a_4r+a_6$, and let $P\in E(k)$ have order $4$. Write $[2]P=(r_2,s_2)$. The variable change

$$
u=r-r_2,\qquad v=s+\frac{a_1r+a_3}{2},
$$

defined over $k$, takes $E$ to a Weierstrass curve $E'$ of the form $v^2=u^3+a_2'u^2+a_4'u$ over $k$. The induced bijection $E(k)\to E'(k)$, which sends the point at infinity to the point at infinity, is a group isomorphism; it sends $P$ to a point $P'$ of order $4$ with $[2]P'=(0,0)$.

## Depends on

None.

## Proof depends on

- [Variable changes give additive equivalences of points](../../weierstrass-curves/variable-change-add-equiv.md)

## Sources

- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>, proof of Theorem 2.1, the first two reductions (completing the square to remove $a_1$ and $a_3$, then translating $[2]P$ to $(0,0)$, which makes $a_6=0$), p. 4.
