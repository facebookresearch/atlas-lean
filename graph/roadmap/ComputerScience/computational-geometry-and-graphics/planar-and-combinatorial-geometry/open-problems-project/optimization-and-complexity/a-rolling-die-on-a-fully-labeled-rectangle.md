# A rolling die on a fully labeled rectangle

**Question as posed (TOPP 68).** Start a numbered unit die aligned with the square grid at the origin corner of a rectangular board. Each square bears a label from one to six. What is the complexity of deciding whether edge rolls can visit every square exactly once with its label on the upper face of the die at that visit?

## Depends on

- [Graph with a Hamiltonian path](../../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-path.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Track both the occupied square and the cube orientation. The rectangular board is fully labeled: the variant allowing free cells outside an arbitrary labeled region is a different problem.

## Sources

- [The Open Problems Project, problem 68](https://topp.openproblem.net/p68).
