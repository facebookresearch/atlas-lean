# Input parameters for cylindrical algebraic decomposition in motion planning

Fix a semi-algebraic motion planning instance and the family $\mathcal F$ of input
polynomials used to describe its obstacle region $C_{\mathrm{obs}}$. The three parameters
in LaValle's bound for cylindrical algebraic decomposition are

- $n=\dim C$, the dimension of the configuration space;
- $m=|\mathcal F|$, the number of polynomials in that description;
- $d$, the largest total degree among those polynomials. This maximum ranges over the
  terms with nonzero coefficient, taking the sum of the exponents in each term. It
  presupposes at least one such term.

The coordinate count $N$ of a representation $C\subseteq\mathbb R^N$ can exceed $n$.

## Depends on

- [Semi-algebraic motion planning queries](semialgebraic-motion-planning-queries.md)
- [Configuration-space obstacle region](../configuration-spaces-for-motion-planning/c-obs.md)
- [Rational polynomial predicates for motion planning](rational-polynomial-predicates.md)

## Proof depends on

None.

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
  [§6.5.3, p. 305](https://lavalle.pl/planning/node306.html), the three input parameters
  for general algorithms.
- The same book, [§4.4.1, pp. 169–170, (4.47)–(4.49)](https://lavalle.pl/planning/ch4.pdf)
  for total degree and [§6.4.1, p. 282](https://lavalle.pl/planning/node287.html)
  for the distinction between dimension and coordinate count.
- Page numbers are those of the author's free online version of the book
  (<https://lavalle.pl/planning/>, read 19 December 2026); the printed edition was not
  checked (not read; unverified).
