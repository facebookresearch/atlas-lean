# Rational transfer matrix

For a finite state index type over a field, the `(i,j)` entry
of the transfer matrix of `(A,B,C,D)` is the image in `RatFunc K` of the polynomial
`(C adj(XI - A) B) i j + D i j * A.charpoly`, divided by the image of `A.charpoly`.
The constant matrix entries are embedded as constant polynomials, and the denominator need
not be reduced. This is the adjugate form of Åström–Murray, §9.2, equation (9.4).
