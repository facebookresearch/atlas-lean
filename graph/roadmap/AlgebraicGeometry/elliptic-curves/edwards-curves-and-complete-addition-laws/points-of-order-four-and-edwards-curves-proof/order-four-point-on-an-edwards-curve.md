# A point of order four on an Edwards curve

On the Edwards curve $x^2+y^2=1+dx^2y^2$, the Edwards sums give $(1,0)+(1,0)=(0,-1)$ and $(0,-1)+(0,-1)=(0,1)$, so $(1,0)$ has order $4$ for the Edwards addition law.

**Theorem.** Let $k$ be a field with $\operatorname{char}k\ne2$, let $d\in k$ with $d\ne0$ and $d\ne1$, and let $C$ be the [Edwards curve](../twisted-edwards-curve.md) $x^2+y^2=1+dx^2y^2$ with the [Edwards addition law](../twisted-edwards-addition-law.md) ($a=1$). The points $(1,0)$, $(0,-1)$ and $(0,1)$ lie on $C$, every Edwards sum below is defined (its value of $dx_1x_2y_1y_2$ is $0$), and

$$
(1,0)+(1,0)=(0,-1),\qquad (0,-1)+(0,-1)=(0,1),
$$

where $(0,1)$ is the neutral element and $(1,0)\ne(0,1)$, $(0,-1)\ne(0,1)$. Hence $(1,0)$ has order exactly $4$.

## Depends on

- [Twisted Edwards curve](../twisted-edwards-curve.md)
- [Twisted Edwards addition law](../twisted-edwards-addition-law.md)

## Proof depends on

None.

## Sources

- D. J. Bernstein, P. Birkner, M. Joye, T. Lange and C. Peters, "Twisted Edwards curves", *Progress in Cryptology (AFRICACRYPT 2008)*, LNCS 5023, Springer, 2008, pp. 389–405, doi:10.1007/978-3-540-68164-9_26; numbering from the authors' version of 2008-03-13, <https://cr.yp.to/newelliptic/twisted-20080313.pdf>, Section 2, review of Edwards curves (the neutral element $(0,1)$, the point $(0,-1)$ of order $2$ and the points $(\pm1,0)$ of order $4$, p. 2), and proof of Theorem 3.3 ($(1,0)$ has order $4$, p. 5).
