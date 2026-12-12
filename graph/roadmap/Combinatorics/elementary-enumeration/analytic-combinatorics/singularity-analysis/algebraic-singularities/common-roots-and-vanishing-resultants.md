# Common roots and vanishing resultants

Let $K$ be a field with algebraic closure $\overline K$, let $\ell,m\ge0$ be integers with $\ell+m\ge1$, and let $P(x)=\sum_{j=0}^{\ell}a_jx^{\ell-j}$ and $Q(x)=\sum_{k=0}^{m}b_kx^{m-k}$ be polynomials in $K[x]$, with $\operatorname{Res}_{\ell,m}(P,Q)$ their [resultant with prescribed degrees $\ell$ and $m$](sylvester-resultant-with-prescribed-degrees.md).

1. If $P$ and $Q$ have a common root in $\overline K$, then $\operatorname{Res}_{\ell,m}(P,Q)=0$.
2. If $\operatorname{Res}_{\ell,m}(P,Q)=0$, then $a_0=b_0=0$, or $P$ and $Q$ have a common root in $\overline K$.

A polynomial whose coefficients all vanish has every element of $\overline K$ as a root. The hypothesis $\ell+m\ge1$ excludes $\ell=m=0$, which Flajolet and Sedgewick do not treat: there the determinant is empty and the resultant is $1$.

## Depends on

- [Sylvester resultant with prescribed degrees](sylvester-resultant-with-prescribed-degrees.md)

## Remarks

The source's claims beyond the statement above. Flajolet and Sedgewick, Appendix B.1, printed p. 740: "Equating the resultant to 0 thus provides a necessary condition for the existence of common roots, but not always a sufficient one."

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, Appendix B.1, "Resultants", properties (i) and (ii) and the sketch of the proof of (i), printed pp. 739–740. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
