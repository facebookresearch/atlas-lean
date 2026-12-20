# Binary inputs for motion planning

Fix a family $\mathcal I$ of semi-algebraic motion planning instances with their query pairs,
and fix a bitstring encoding $E$ of that family. The input size of $I\in\mathcal I$ is
$|E(I)|$, the number of bits in the entire encoded instance.

For this encoding the path-existence language is

$$
L_E=\{E(I): I\in\mathcal I\text{ and the path problem of }I\text{ is solvable}\}.
$$

The decision problem accepts exactly the words in $L_E$. In particular it rejects words
that encode no instance. The choice of $E$ includes how to represent the endpoints.

## Depends on

- [Semi-algebraic motion planning queries](semialgebraic-motion-planning-queries.md)
- [Solvable path problem](../configuration-spaces-for-motion-planning/solvable.md)
- [Bitstring encodings](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bitstring-encoding.md)
- [Encoding function of a bitstring encoding](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bit-encode.md)
- [Decision problems](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Language of a decision problem](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/lang-of.md)

## Proof depends on

None.

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
  [Formulation 4.1, items 5–7](https://lavalle.pl/planning/node160.html) for the query,
  [§6.5.1, pp. 299–300](https://lavalle.pl/planning/ch6.pdf) for the binary language and
  [§6.5.1, p. 302](https://lavalle.pl/planning/node303.html) for input size relative to the encoding.
- Page numbers are those of the author's free online version of the book
  (<https://lavalle.pl/planning/>, read 19 December 2026); the printed edition was not
  checked (not read; unverified).
