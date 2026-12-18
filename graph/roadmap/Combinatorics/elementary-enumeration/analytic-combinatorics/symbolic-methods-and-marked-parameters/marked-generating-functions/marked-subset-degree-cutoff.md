# Degree cutoff for marked finite subsets

Let $B$ be a set of objects with positive integer sizes and finitely many objects of each size. Let $d$ be a nonnegative integer and give each object $b$ a mark vector $(\kappa_1(b),\ldots,\kappa_d(b))$ of nonnegative integers. Take $t,u_1,\ldots,u_d$ to be distinct commuting indeterminates. For any subset $C$ of $B$, let $A_C$ be the ordinary marked series of all finite subsets of $C$, using the sum of the member sizes as size and the coordinatewise sum of the member marks as marks. The empty subset has size zero and all marks zero. For every nonnegative integer $m$, let $B_{\le m}$ consist of the objects of size at most $m$. Then in $\mathbb Q[u_1,\ldots,u_d][[t]]$,

$$A_B\equiv A_{B_{\le m}}\pmod{t^{m+1}}.$$

Here the congruence means equality of the coefficients of $t^0,\ldots,t^m$ as polynomials in the marks.

## Depends on

- [Parameters on a combinatorial class](combinatorial-parameter.md)
- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Finite-subset construction for unlabelled classes](../ordinary-symbolic-method/powerset-construction.md)

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, Analytic Combinatorics, 1st ed., Cambridge University Press, 2009, ISBN 978-0-521-89806-5, Theorem I.1, powerset proof following Eq. (23), p. 29; Theorem III.1, pp. 165–166.
