# Twisted Edwards addition law

On $ax^2+y^2=1+dx^2y^2$, the twisted Edwards addition law uses the same formula for addition and doubling whenever both denominators are nonzero. Its neutral element is $(0,1)$.

Let $k$ be a field with $\operatorname{char}k\ne2$, let $a,d\in k$ with $a\ne0$, $d\ne0$, $a\ne d$, and let $E_{a,d}:ax^2+y^2=1+dx^2y^2$ be the [twisted Edwards curve](twisted-edwards-curve.md). For any two pairs $(x_1,y_1),(x_2,y_2)\in k^2$, define

$$
(x_1,y_1)+(x_2,y_2)=\left(\frac{x_1y_2+y_1x_2}{1+dx_1x_2y_1y_2},\ \frac{y_1y_2-ax_1x_2}{1-dx_1x_2y_1y_2}\right).
$$

Here $t/0=0$ for every $t\in k$. The *twisted Edwards addition law* uses this formula on points of $E_{a,d}$ with $dx_1x_2y_1y_2\notin\{1,-1\}$, so neither denominator vanishes. Under this condition the [sum lies on the curve](edwards-addition-law-preserves-the-curve.md). The same formula serves for doubling, that is, for $(x_1,y_1)=(x_2,y_2)$.

## Remarks

The source's claims beyond the statement above. The point $(0,1)$ is neutral, and the negative of $(x,y)$ is $(-x,y)$. The point $(0,-1)$ has order $2$, and when $a$ is a square in $k$ the points $(\pm1/\sqrt a,0)$ have order $4$. On Bernstein and Lange's Edwards curves $x^2+y^2=c^2(1+dx^2y^2)$ the addition law has denominators $c(1\pm dx_1x_2y_1y_2)$; for $c=1$ it is the law on $E_{1,d}$.

## Sources

- D. J. Bernstein, P. Birkner, M. Joye, T. Lange and C. Peters, "Twisted Edwards curves", *Progress in Cryptology (AFRICACRYPT 2008)*, LNCS 5023, Springer, 2008, pp. 389–405, doi:10.1007/978-3-540-68164-9_26; numbering from the authors' version of 2008-03-13, <https://cr.yp.to/newelliptic/twisted-20080313.pdf>, Section 6, p. 11 (addition, doubling, neutral element and inverse).
- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Chapter 9, equation (9.14) (the group operation on twisted Edwards models, with identity $(0,1)$ and inverse $(-x,y)$) and Exercise 9.12.16 (points of orders $2$ and $4$).
- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>, Section 3, opening (the addition law on $x^2+y^2=c^2(1+dx^2y^2)$, with denominators $c(1\pm dx_1x_2y_1y_2)$).
