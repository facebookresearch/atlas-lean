# Uniqueness of normal forms in System F

Every [well-typed scoped term of System F](system-f/the-five-typing-rules-of-pure-system-f/typing.md) reduces in zero or more [full reduction steps](system-f/scoped-pure-system-f/full-step.md) to exactly one normal form. A normal form is a term with no further step. Strong normalization gives existence, and confluence makes any two normal forms of the same term syntactically equal.

## Depends on

- [Extrinsic typing of pure System F terms](system-f/the-five-typing-rules-of-pure-system-f/typing.md)
- [One-step full reduction of System F terms](system-f/scoped-pure-system-f/full-step.md)

## Proof depends on

- [Strong normalization of System F](normalization-and-logical-relations/strong-normalization-of-system-f.md)
- [Confluence of full reduction in System F](confluence-of-full-reduction-in-system-f.md)

## Sources

- J.-Y. Girard, Y. Lafont and P. Taylor, [*Proofs and Types*](https://www.paultaylor.eu/stable/prot.pdf), Cambridge University Press, 1989, Chapter 14, opening theorem and following paragraph, p. 113. Section 4.1, pp. 22–23, gives the uniqueness argument from Church–Rosser.
