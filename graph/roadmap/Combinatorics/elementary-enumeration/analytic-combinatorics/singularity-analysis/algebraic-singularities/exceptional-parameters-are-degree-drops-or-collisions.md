# Exceptional parameters are degree drops or root collisions

Let $P(z,y)=p_0(z)y^d+\dots+p_d(z)$ and $E(P)$ be as in [Exceptional set of an algebraic relation](exceptional-set-of-a-polynomial-relation.md). For $z_0\in\mathbb C$, $z_0\in E(P)$ if and only if $p_0(z_0)=0$ or the polynomial $P(z_0,y)\in\mathbb C[y]$ has a multiple root, a root of multiplicity at least $2$. Thus $E(P)$ is the union of the zeros of $p_0$ and of the parameters $z_0$ with $p_0(z_0)\ne0$ at which $P(z_0,y)$ has a repeated root. For $z_0\notin E(P)$ the equation $P(z_0,y)=0$ has exactly $d$ distinct solutions $y\in\mathbb C$.

## Depends on

- [Exceptional set of an algebraic relation](exceptional-set-of-a-polynomial-relation.md)
- [Multiple roots are the roots shared with the derivative](multiple-roots-and-the-derivative.md)

## Proof depends on

- [Sylvester resultant with prescribed degrees](sylvester-resultant-with-prescribed-degrees.md)
- [Specialising the coefficients of a resultant](specialising-the-coefficients-of-a-resultant.md)
- [Common roots and vanishing resultants](common-roots-and-vanishing-resultants.md)
- [Fundamental theorem of algebra](fundamental-theorem-of-algebra.md)

## Proof outline

The Sylvester determinant defining $R_P$ is the determinant of Mathlib's Sylvester matrix $S_{d,d-1}(P,\partial_yP)$ transposed, with its rows and its columns in reverse order, so $R_P=\operatorname{Res}_{d,d-1}(P,\partial_yP)$. Specialising the coefficients along evaluation at $z_0$ gives $R_P(z_0)=\operatorname{Res}_{d,d-1}\bigl(P(z_0,y),\partial_yP(z_0,y)\bigr)$, which by the same identification is the Sylvester determinant of order $2d-1$ of $P(z_0,y)$ and $\partial_yP(z_0,y)$ with $\ell=d$ and $m=d-1$, also when $p_0(z_0)=0$. If $p_0(z_0)=0$, the first column of that determinant, whose only entries that can be nonzero are $p_0(z_0)$ and $d\,p_0(z_0)$, vanishes. If $p_0(z_0)\ne0$, the common-roots criterion over $\mathbb C$, which is algebraically closed, shows that $R_P(z_0)=0$ exactly when $P(z_0,y)$ and $\partial_yP(z_0,y)$ have a common root, that is, when $P(z_0,y)$ has a multiple root. A polynomial of degree $d$ over $\mathbb C$ without multiple roots has $d$ distinct roots.

## Remarks

The source's claims beyond the statement above. Flajolet and Sedgewick, §VII.7.1, printed p. 496: "At a point $z_0$ such that $p_0(z_0) = 0$, some of the branches escape to infinity, thereby ceasing to be analytic. At a point $z_0$ where the resultant polynomial $R(z)$ vanishes but $p_0(z) \ne 0$, then two or more branches collide."

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VII.7.1, the two cases before (78), the definition (78) and the sentence "If $z \notin \Xi[P]$, then we have a guarantee that there exist $d$ distinct solutions to $P(z, y) = 0$, since $p_0(z) \ne 0$ and $\partial_y P(z, y) \ne 0$", printed p. 495, and the discussion of exceptional points, printed p. 496; Appendix B.1, "Resultants", properties (i) and (ii), printed pp. 739–740. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
