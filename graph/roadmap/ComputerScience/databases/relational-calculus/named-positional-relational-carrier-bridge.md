# Named and positional relational carriers

This node collects the correspondence between the named and positional (unnamed) perspectives on
relational tuples and queries.

## Expansion

The remaining questions concern relations and changes of value domain:

1. How does the tuple bijection for a fixed enumeration of each schema transport projection,
   renaming and natural join of finite relations to operations on positional tuples?
2. For a safe conjunctive query with constants on an instance over a nonempty domain $D$, does
   the image of its answer set under an injection of the instance values and query constants
   into $\mathbb{N}$ equal the answers after encoding both the instance and the query constants?
3. For two safe, arity-checked conjunctive queries with constants over an infinite domain $D$,
   is containment over $D$ equivalent to containment over $\mathbb{N}$ after applying a single
   injection of their combined set of constants into $\mathbb{N}$?

Neither query question assumes a bijection between $D$ and $\mathbb{N}$.

## Depends on

- [Tuple](../relational-algebra/tuple.md)
- [Reading a named tuple in column order](named-tuple-column-order.md)
- [Reindexing a tuple in positional coordinates](tuple-reindexing-coordinates.md)
- [Projection of a relation](../relational-algebra/project.md)
- [Renaming of attributes](../relational-algebra/rename.md)
- [Natural join](../relational-algebra/join.md)
- [Conjunctive query with constants](../conjunctive-queries-and-join-processing/conjunctive-queries/query.md)
- [Range restriction](../conjunctive-queries-and-join-processing/conjunctive-queries/safe.md)
- [Relational schema](../conjunctive-queries-and-join-processing/conjunctive-queries/schema.md)
- [Answers over the natural numbers](../conjunctive-queries-and-join-processing/conjunctive-queries/answers-2.md)
- [Containment over the natural numbers](../conjunctive-queries-and-join-processing/conjunctive-queries/contained-2.md)
- [Canonical database](../conjunctive-queries-and-join-processing/conjunctive-queries/canon-db-2.md)

## Sources

- D. L. Poole and A. K. Mackworth, [*Artificial Intelligence: Foundations of Computational Agents*](https://artint.info/2e/html2e/ArtInt2e.A1.S3.html), 2nd ed. (Cambridge University Press, 2017; authors' online edition), §A.3, definition of a tuple before Example A.2, for indexing by variables rather than by integers.
