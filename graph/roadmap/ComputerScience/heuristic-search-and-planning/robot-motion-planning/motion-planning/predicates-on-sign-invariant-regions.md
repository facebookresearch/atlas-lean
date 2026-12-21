# Polynomial predicates are constant on sign-invariant regions

Let $\varphi$ be a quantifier-free rational polynomial predicate on $\mathbb R^N$ and let
$\mathcal F$ be the family of polynomials in its atoms. Consider a finite partition of
$\mathbb R^N$ into connected regions such that, on each region, every $f\in\mathcal F$
has constant sign (negative, zero or positive).

For each region $R$ and any sample point $s\in R$,

$$
\forall x\in R,\qquad \varphi(x)\ \Longleftrightarrow\ \varphi(s).
$$

## Depends on

- [Rational polynomial predicates for motion planning](rational-polynomial-predicates.md)

## Proof depends on

None.

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
  [§6.4.1, pp. 285–286](https://lavalle.pl/planning/ch6.pdf), the sign partition after (6.16)
  and the argument about evaluating the predicate at one point per region just before §6.4.2.
- Page numbers are those of the author's free online version of the book
  (<https://lavalle.pl/planning/>, read 19 December 2026); the printed edition was not
  checked (not read; unverified).
