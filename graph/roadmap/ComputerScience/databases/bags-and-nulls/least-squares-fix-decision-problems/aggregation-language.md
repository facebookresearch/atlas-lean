# The aggregation language in the undecidability theorem

Bertossi, Bravo, Franconi and Lopatenko consider [extended linear denials](../least-squares-fixes-of-numerical-databases.md) together with aggregation constraints. A filtering constraint selects the tuples to aggregate. A multi-attribute constraint permits arithmetic combinations of attributes as arguments of a sum, including a product of attributes. In a single-relation constraint, the attributes in the aggregation constraint all belong to one relation. This last qualification concerns the aggregation constraint, not every denial in the input.

## Expansion

Theorem 1 also calls the aggregation constraints “complex.” Section 2 defines the three qualifications above but gives no separate syntax for “complex.” Appendix A.2 uses an equality between two filtered sums of products on the same relation. A precise presentation of the input language must distinguish the syntax supported by the source from the one aggregate expression in its example; the example is not a definition of the whole language.

## Depends on

- [Numerical databases, extended linear denials and aggregation constraints](../least-squares-fixes-of-numerical-databases.md)

## Proof depends on

None; this is a question about the constraint syntax.

## Sources

- L. Bertossi, L. Bravo, E. Franconi and A. Lopatenko, [DBPL 2005](https://doi.org/10.1007/11601524_17), §2, pp. 265–266, and §4, Theorem 1, p. 269; [arXiv:cs/0503032v3](https://arxiv.org/abs/cs/0503032v3), Appendix A.2, last displayed aggregation constraint.
