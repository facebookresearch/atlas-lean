# Exceptional set of an algebraic relation

Let $P\in\mathbb C[z,y]$ be [irreducible](../../../../../Algebra/divisibility-and-gcd/irreducible-elements.md) with $y$-degree $d\ge1$, written

$$P(z,y)=p_0(z)y^d+p_1(z)y^{d-1}+\dots+p_d(z),\qquad p_0\ne0.$$

Let $R_P=R\bigl(P(z,y),\partial_yP(z,y),y\bigr)$ be the resultant with respect to $y$, formed over the field $\mathbb C(z)$, of $P$ and

$$\partial_yP(z,y)=d\,p_0(z)y^{d-1}+(d-1)\,p_1(z)y^{d-2}+\dots+p_{d-1}(z),$$

whose degrees in $y$ are $\ell=d$ and $m=d-1$. Writing $P=\sum_{j=0}^{\ell}a_jy^{\ell-j}$ and $\partial_yP=\sum_{k=0}^{m}b_ky^{m-k}$, it is the Sylvester determinant of order $\ell+m$ whose row $i$, for $1\le i\le m$, has $a_j$ in column $i+j$ for $0\le j\le\ell$, whose row $m+i$, for $1\le i\le\ell$, has $b_k$ in column $i+k$ for $0\le k\le m$, and whose other entries are $0$. Its entries lie in $\mathbb C[z]$, so $R_P$ is a polynomial in $z$, called the discriminant of $P$ here in the source's convention, with $y$ as the main variable and $z$ as a parameter; it is $(-1)^{d(d-1)/2}p_0$ times the usual discriminant. For $P=zy+1$ it is $z$ rather than $1$. The *exceptional set* of $P$ is the set of its complex zeros,

$$E(P)=\{z\in\mathbb C:\ R_P(z)=0\}.$$

## Depends on

- [Irreducible elements in a monoid](../../../../../Algebra/divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VII.7.1, the definition (78) and the sentence after it, printed p. 495; Appendix B.1, "Resultants", the Sylvester determinant (1) and the sentence after it, printed p. 739. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
