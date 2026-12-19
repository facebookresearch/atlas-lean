# Protocol sessions in UC

Fix a protocol $\pi$ and a session identifier $s$ in a run. The **top-level
instances** of this session are all machine instances whose code is $\pi$
and whose session identifier is $s$, irrespective of their party identifiers.

The **session** includes these instances and their subroutines. More precisely,
start with the top-level instances and close the set under the following rules:

- Include each instance that has received an input from a member.
- Include each instance that has received a subroutine output from a member
  other than a top-level instance.

## Depends on

- [External writes in UC](uc-external-writes.md)

## Sources

- Daniel Rausch, Ralf Küsters and Céline Chevalier, [*Embedding the UC Model into the IITM Model*](https://publ.sec.uni-stuttgart.de/rauschkuesterschevalier-eurocrypt-2022.pdf), EUROCRYPT 2022, §2.1, p. 8 of the authors' Stuttgart copy (session definition following Definition 1).
