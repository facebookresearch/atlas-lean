# Pfister's theorem on the number of squares

Let $R$ be a real closed field and $n \ge 1$. Every positive semidefinite polynomial $f \in R[X_1, \dots, X_n]$, that is, every $f$ with $f(x) \ge 0$ for all $x \in R^n$, is a sum of $2^n$ squares in the field of rational functions $R(X_1, \dots, X_n)$.

For $n = 2$ the number $4$ cannot be lowered: there is a positive semidefinite polynomial of degree $6$ in $\mathbb{R}[X_1, X_2]$ that is not a sum of $3$ squares in $\mathbb{R}(X_1, X_2)$ (Cassels, Ellison and Pfister). A positive semidefinite polynomial of degree at most $4$ in $R[X_1, X_2]$ is a sum of $3$ squares in $R(X_1, X_2)$ (Hilbert, 1888, with squares of polynomials; see [Hilbert's theorem on sums of squares of forms](hilbert-theorem-on-sums-of-squares-of-forms.md)).

Let $p(K)$ be the least $p$ such that every sum of squares in a field $K$ is a sum of $p$ squares. For $n \ge 2$,

$$n + 2 \le p(\mathbb{R}(X_1, \dots, X_n)) \le 2^n ,$$

and whether the upper bound is attained for $n \ge 3$ is an open question.

## Proof depends on

- [Artin's theorem on positive semidefinite polynomials](artin-theorem.md)
- [Every diagonal quasi-Pfister form is round](../../../../LinearAlgebra/bilinear-and-quadratic-forms/isotropy-pfister-and-round-forms/pfister-is-round.md)

## Expansion

This page is still to be broken down. A good expansion builds on the pages on [the diagonal quasi-Pfister form](../../../../LinearAlgebra/bilinear-and-quadratic-forms/isotropy-pfister-and-round-forms/quasi-pfister-forms/pfister.md), which is a Pfister form when $2 \ne 0$, and on [its roundness](../../../../LinearAlgebra/bilinear-and-quadratic-forms/isotropy-pfister-and-round-forms/pfister-is-round.md), by which the nonzero values of a Pfister form are a group. It has a statement page for the third input of the proof, beside Artin's theorem and roundness: the theorem of Tsen and Lang, that over a field of transcendence degree $n$ over an algebraically closed field every form of degree $d$ in more than $d^n$ variables has a nontrivial zero, of which [Tsen's theorem](../../../../FieldTheory/extensions-and-closure/tsen.md) is the case of the field $k(X)$. The lower bound $n + 2$, the polynomial of Cassels, Ellison and Pfister, and Hilbert's result for polynomials of degree at most $4$ are results of their own and belong on pages of their own.

## Sources

- A. Pfister, *Zur Darstellung definiter Funktionen als Summe von Quadraten*, Invent. Math. 4 (1967), 229–237.
- O. Benoist, *On Hilbert's 17th problem in low degree*, Algebra Number Theory 11 (2017), 929–959: Section 0.1, which cites Theorem 1 of Pfister's paper and the results of Hilbert and of Cassels, Ellison and Pfister, and Section 0.2 with Question 0.2 for the bounds on $p(\mathbb{R}(X_1, \dots, X_n))$ (read in arXiv:1602.07330v2).
- J. W. S. Cassels, W. J. Ellison and A. Pfister, *On sums of squares and on elliptic curves over function fields*, J. Number Theory 3 (1971), 125–149.
- D. Hilbert, *Ueber die Darstellung definiter Formen als Summe von Formenquadraten*, Math. Ann. 32 (1888), 342–350, for polynomials of degree at most $4$ in two variables, as Benoist's Section 0.1 cites it.
