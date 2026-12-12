# The reduction from integer Diophantine solvability

Given a polynomial equation with integer coefficients, the proof of Theorem 1 constructs an instance $D$ and constraints $IC$ such that the equation has an integer solution if and only if $D$ has a least-squares fix with respect to $IC$. This is a computable reduction; the proof does not claim a polynomial bound for this construction.

## Proof sketch

Appendix A.2 illustrates the construction with

$$
2x^3y^2+3xy+105=x^2y^3+y^2.
$$

It introduces a relation for each term. Three columns for $x$ and three for $y$ accommodate their maximum exponents. Zeros mark the occurrences to be filled; unused factors start at one. Copies of a variable term have distinct keys, one copy per unit of its coefficient. The constant term has one row with constant column $105$. Extended denials compare columns, both within a row and across rows and terms, to enforce common values for occurrences of a variable and the fixed factors. The authors append the term tables into one relation, relate their entries by key and compare two filtered sums of products on the appended relation. They also describe using just the appended relation for the denials. In the stated correspondence a fix supplies a solution, and a solution supplies a fix; [Proposition 1](minimum-fix.md) supplies a least-squares fix in the latter direction.

## Expansion

A general encoding must specify the columns and denials for an arbitrary input and justify both directions. In the printed example the columns are ordered $X_1,X_2,X_3,Y_1,Y_2,Y_3,C,K$, but the last display filters on $x_6<7$ and $x_6>6$. The table lists $K$ eighth, not sixth. The text also describes the example’s attributes as natural-valued, whereas Appendix A.1 states the reduction for integer solutions. These details need a sourced account before the displayed example can be used as a general reduction. The later journal account describes a different encoding with a signed constant column and one sum equal to zero.

## Depends on

- [Hilbert’s tenth problem over a ring, with integer coefficients and unknowns here](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Least-squares fixes and the existence problem](../least-squares-fixes-of-numerical-databases.md)
- [The aggregation language in Theorem 1](aggregation-language.md)
- [Computable mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [A fix implies the existence of a least-squares fix](minimum-fix.md)

## Sources

- L. Bertossi, L. Bravo, E. Franconi and A. Lopatenko, [DBPL 2005](https://doi.org/10.1007/11601524_17), Theorem 1 and its proof sketch, p. 269; [arXiv:cs/0503032v3](https://arxiv.org/abs/cs/0503032v3), Appendix A.1 (proof of Theorem 1) and Appendix A.2 (equation (5), term tables, combined relation and final sum).
- The same authors, [*The complexity and approximation of fixing numerical attributes in databases under integrity constraints*](https://doi.org/10.1016/j.is.2008.01.005), *Information Systems* (2008), §7.3, Theorem 10; [authors’ extended text](https://www.scs.carleton.ca/~bertossi/papers/longIS07.pdf), Appendix B, general construction and final aggregation constraint.
