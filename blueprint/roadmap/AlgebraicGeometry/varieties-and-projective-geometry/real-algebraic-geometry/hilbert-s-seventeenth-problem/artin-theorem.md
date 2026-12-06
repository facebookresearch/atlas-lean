# Artin's theorem on positive semidefinite polynomials

Let $R$ be a real closed field, for instance the field $\mathbb{R}$ of real numbers, and let $n \ge 1$. Let $f \in R[X_1, \dots, X_n]$ be *positive semidefinite*: $f(x_1, \dots, x_n) \ge 0$ for all $x_1, \dots, x_n \in R$. Then $f$ is a sum of squares in the field of rational functions $R(X_1, \dots, X_n)$: there are $r \ge 0$ and $g_1, \dots, g_r \in R(X_1, \dots, X_n)$ with

$$f = g_1^2 + \dots + g_r^2 .$$

Equivalently, there is a nonzero polynomial $h$ such that $h^2 f$ is a sum of squares of polynomials.

Here the order on $R$ is its unique order, in which the nonnegative elements are the squares.

## Expansion

This page is still to be broken down. A good expansion has definition pages for orderings of a field and for formally real and real closed fields, and statement pages for the three steps of the proof: in a field of characteristic not $2$, an element that is nonnegative in every ordering of the field is a sum of squares (Artin and Schreier); every ordered field has a real closure; and if $f$ is negative in some ordering of $R(X_1, \dots, X_n)$, then $f$ is negative at some point of $R^n$, which follows from the Artin–Lang homomorphism theorem.

## Sources

- E. Artin, *Über die Zerlegung definiter Funktionen in Quadrate*, Abh. Math. Sem. Univ. Hamburg 5 (1927), 100–115.
- O. Benoist, *On Hilbert's 17th problem in low degree*, Algebra Number Theory 11 (2017), 929–959: Section 0.1, where the theorem is stated for a real closed field $R$ (read in arXiv:1602.07330v2).
- J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 36, Springer, 1998, Chapter 1, *Ordered Fields, Real Closed Fields*, pp. 7–21, for the order of a real closed field. That its nonnegative elements are the squares is Mathlib's `IsRealClosed.nonneg_iff_isSquare`.
- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 17, pp. 465–466. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- A. Pfister, *Hilbert's seventeenth problem and related problems on definite forms*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 483–489.
