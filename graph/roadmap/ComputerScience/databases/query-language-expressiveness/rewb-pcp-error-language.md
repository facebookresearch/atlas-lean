# The error language in the reduction from Post correspondence

Fix $i\geq1$ and a Post correspondence instance $P$ with tile alphabet $\Sigma$ and $N$ tiles. Let $\Gamma$ be $\Sigma$ together with its $N$ tile markers and the delimiter $\#$. In a binding expression, $\Gamma^*$ denotes arbitrary sequences of these letters with arbitrary data. Let $r_i$ be the binding witness of Definition 3.1. The intended error language consists of the words in

$$
L(\Gamma^*\,\#\,r_i\,\#\,\Gamma^*)
$$

that are not [data-word encodings](rewb-pcp-encodings.md) of any solution of $P$. In an encoding the data for successive non-marker positions, written $1,\ldots,r$ in Appendix A.3, are arbitrary distinct values, paired across the two sides and distinct from the marker and delimiter data. A consistent renaming of those data is not an encoding error. The complement is relative to the displayed language.

## Construction in the source

In the proof idea of Theorem 3.4 (p. 117:7; full version, Appendix A.3, pp. 16–17), Praveen and Srivathsan propose an expression $\Delta$ as a union of tests. Some test the two letter projections against the allowed tile blocks. Others look for repeated data, mismatched data at corresponding markers or letters, or different labels carrying a corresponding datum. The authors place a binding to the left of $\#\,r_i\,\#$ and test it on the right, one binding level above the witness.

## Depends on

- [Encoded solutions, tile markers and delimiters](rewb-pcp-encodings.md)
- [Data languages, binding expressions and the witness $r_i$](regular-expressions-with-binding-and-levels.md)

## Proof depends on

None for the language definition.

## Sources

- M. Praveen and B. Srivathsan, [*Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity*](https://doi.org/10.4230/LIPIcs.ICALP.2016.117), ICALP 2016, §3, proof idea of Theorem 3.4, p. 117:7. The [full version](https://arxiv.org/abs/1603.00658v2), Appendix A.3, pp. 16–17, gives the alphabet, disjuncts and proposed expression.
