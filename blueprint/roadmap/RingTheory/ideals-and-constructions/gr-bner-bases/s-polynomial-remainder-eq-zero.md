# S-polynomials of a Gröbner basis reduce to zero

Let $k$ be a field and fix a monomial order on the monomials of the polynomial ring
$k[x_i : i \in \sigma]$. If $G$ is a Gröbner basis of an ideal $I$ and $g, h \in G$, then every
remainder of the S-polynomial $S(g, h)$ on division by $G$ is zero: the easy direction of
Buchberger's criterion, since $S(g, h) \in I$.

## Sources

- D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Ch. 2 §6, Theorem 6.
- B. Hassett, *Math 465 Lecture Notes*, spring 2002, Lecture 5 (25 January 2002), Theorem 5.2, direction ⇒; the course takes $k$ of characteristic zero unless stated otherwise (Lecture 1, Section 1.2)
  (<https://www.math.brown.edu/bhassett/teaching/465spring02/465lec5.pdf>).
- H. Sterk, *Algebra 3: algorithms in algebra*, lecture notes, 2003–2004, over a field $k$ (Section 1.2): Theorem 1.6.8,
  p. 9, direction "only if", for a basis of a nonzero ideal, with Theorem 1.5.6(c), p. 7, by which the remainder does not
  depend on the division (<https://sterk.win.tue.nl/algebra3/hoofd.pdf>).
- Both sources take finitely many variables and a finite $G$, and both state it for the remainder of their division
  algorithm; Sterk takes pairs of distinct elements, and for $g = h$ the S-polynomial is $0$.
