# Exceptional set of an algebraic relation

Let $P\in\mathbb C[z,y]$ be irreducible with $y$-degree $d\ge1$, written

$$P(z,y)=p_0(z)y^d+p_1(z)y^{d-1}+\dots+p_d(z),\qquad p_0\ne0.$$

Let $R_P=\operatorname{Res}_{d,d-1}(P,\partial_yP)$ be the [resultant with respect to $y$, with prescribed degrees $d$ and $d-1$](sylvester-resultant-with-prescribed-degrees.md), formed over $\mathbb C(z)$, of $P$ and

$$\partial_yP(z,y)=d\,p_0(z)y^{d-1}+(d-1)\,p_1(z)y^{d-2}+\dots+p_{d-1}(z).$$

It is a polynomial in $z$, the discriminant of $P$ with $y$ as the main variable and $z$ as a parameter. The *exceptional set* of $P$ is the set of its complex zeros,

$$E(P)=\{z\in\mathbb C:\ R_P(z)=0\}.$$

## Depends on

- [Sylvester resultant with prescribed degrees](sylvester-resultant-with-prescribed-degrees.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VII.7.1, the definition (78) and the sentence after it, printed p. 495; Appendix B.1, "Resultants", the Sylvester determinant (1), printed p. 739. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
