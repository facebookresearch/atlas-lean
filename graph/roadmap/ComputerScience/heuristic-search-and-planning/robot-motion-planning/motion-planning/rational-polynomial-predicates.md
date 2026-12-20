# Rational polynomial predicates for motion planning

In $N$ real coordinates $x=(x_1,\ldots,x_N)$, an atom compares $f(x)$ with zero, where
$f\in\mathbb Q[x_1,\ldots,x_N]$. The comparison can be any of $=,\ne,<,>,\le,\ge$.

A quantifier-free polynomial predicate is an atom or a formula built from atoms by
conjunction, disjunction and negation. At $x\in\mathbb R^N$ each atom takes the truth
value of its comparison after evaluation at $x$, and the connectives act on these truth values.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
  [§6.4.1, p. 282](https://lavalle.pl/planning/ch6.pdf), the polynomial ring, atoms and predicates before (6.8).
- Page numbers are those of the author's free online version of the book
  (<https://lavalle.pl/planning/>, read 19 December 2026); the printed edition was not
  checked (not read; unverified).
