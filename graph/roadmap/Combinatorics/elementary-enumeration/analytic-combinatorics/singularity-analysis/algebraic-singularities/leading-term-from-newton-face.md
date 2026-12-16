# Leading terms from a Newton face

Write a shifted nonzero polynomial as $Q(x,Y)=\sum_{i,j}q_{ij}x^iY^j$, combining repeated monomials. Suppose a branch satisfying $Q(x,Y(x))=0$ has $Y(x)=b x^s(1+o(1))$ as $x\to0$ on the positive ray, with $b\ne0$ and $s>0$. Let $w=\min_{q_{ij}\ne0}(i+sj)$. Then at least two support points lie on the face $i+sj=w$ and $\sum_{i+sj=w}q_{ij}b^j=0$. Thus a lower supporting edge in this weight convention supplies a candidate $s$ and its restriction supplies the equation for $b$.

## Depends on

- [Newton polygon](../../../../../Algebra/polynomials/multivariate-polynomials/newton-polygon/newton-polygon.md)
- [Restriction of a polynomial to a set of exponents](../../../../../Algebra/polynomials/multivariate-polynomials/newton-polygon/edge-restriction.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VII.7.1, Newton polygon discussion following (81), printed pp. 498–500; authors’ errata, printed p. 499, cancellation wording. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [authors’ errata](https://ac.cs.princeton.edu/errata/), printed p. 499.
