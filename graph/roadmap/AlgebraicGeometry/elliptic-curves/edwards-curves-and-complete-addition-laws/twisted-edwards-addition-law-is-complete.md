# The twisted Edwards addition law is complete when $a$ is a square and $d$ is not

**Theorem.** Let $k$ be a field with $\operatorname{char}k\ne2$, and let $a,d\in k$ with $a\ne0$, $d\ne0$ and $a\ne d$, so that $E_{a,d}:ax^2+y^2=1+dx^2y^2$ is a [twisted Edwards curve](twisted-edwards-curve.md). Suppose that $a$ is a square in $k$ and $d$ is not a square in $k$. Then for all points $(x_1,y_1),(x_2,y_2)\in k^2$ on $E_{a,d}$,

$$
dx_1x_2y_1y_2\ne1\qquad\text{and}\qquad dx_1x_2y_1y_2\ne-1 ;
$$

so the [twisted Edwards addition law](twisted-edwards-addition-law.md) is defined for every pair of points of $E_{a,d}$ with coordinates in $k$, doubling included.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Lemma 9.12.19.
- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>, Theorem 3.3 and the discussion after it (the case $a=1$, with their $c=1$).
- D. J. Bernstein, P. Birkner, M. Joye, T. Lange and C. Peters, "Twisted Edwards curves", *Progress in Cryptology (AFRICACRYPT 2008)*, LNCS 5023, Springer, 2008, pp. 389–405, doi:10.1007/978-3-540-68164-9_26; numbering from the authors' version of 2008-03-13, <https://cr.yp.to/newelliptic/twisted-20080313.pdf>, Section 6.
- L. Chen, D. Moody, K. Randall, A. Regenscheid and A. Robinson, *Recommendations for Discrete Logarithm-based Cryptography: Elliptic Curve Domain Parameters*, NIST SP 800-186, 2023, doi:10.6028/NIST.SP.800-186, Section 2.1.3.
