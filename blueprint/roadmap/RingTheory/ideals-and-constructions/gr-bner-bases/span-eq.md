# A Gröbner basis generates its ideal

Let $k$ be a field and fix a monomial order on the monomials of the polynomial ring
$k[x_i : i \in \sigma]$. If $G$ is a Gröbner basis of an ideal $I$, then $I$ is the ideal generated
by $G$. The proof divides by the nonzero elements of $G$, whose leading coefficients are units, and
applies the remainder criterion.

## Sources

- B. Hassett, *Math 465 Lecture Notes*, spring 2002, Lecture 3 (18 January 2002), Corollary 3.9; the course takes $k$ of characteristic zero unless stated otherwise (Lecture 1, Section 1.2)
  (<https://www.math.brown.edu/bhassett/teaching/465spring02/465lec3.pdf>).
- H. Sterk, *Algebra 3: algorithms in algebra*, lecture notes, 2003–2004, over a field $k$ (Section 1.2): Theorem 1.5.6(b),
  p. 7, for a nonzero ideal (<https://sterk.win.tue.nl/algebra3/hoofd.pdf>).
- Both sources take finitely many variables and a finite $G$.
- D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Ch. 2 §5 (section only).
