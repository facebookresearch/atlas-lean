# The error language in the reduction from Post correspondence

Fix $i\geq1$ and a Post correspondence instance $P$ with tile alphabet $\Sigma$ and $N$ tiles. Let $\Gamma$ be $\Sigma$ together with its $N$ tile markers and the delimiter $\#$. In a binding expression, $\Gamma^*$ denotes arbitrary sequences of these letters with arbitrary data. Let $r_i$ be the binding witness of Definition 3.1. The error language of the reduction consists of the words in

$$
L(\Gamma^*\,\#\,r_i\,\#\,\Gamma^*)
$$

that are not data-word encodings of any solution of $P$. This is a relative complement: words outside the displayed language are not error words.

## Construction in the source

Praveen and Srivathsan propose an expression $\Delta$ as a union of tests. Some test the two letter projections against the allowed tile blocks. Others look for repeated data, mismatched data at corresponding markers or letters, or different labels carrying a corresponding datum. The construction places a binding to the left of $\#\,r_i\,\#$ and tests it on the right, one binding level above the witness.

## Proof obligation for the construction

To identify $L(\Delta)$ with the error language, the disjuncts must accept only non-encodings of the prescribed shape and together cover every such non-encoding, including empty exterior words. The definition of the error language does not assume that identification.

## Depends on

- [Encoded solutions, tile markers and delimiters](rewb-pcp-encodings.md)
- [Data languages, binding expressions and the witness $r_i$](regular-expressions-with-binding-and-levels.md)

## Proof depends on

None for the language definition.

## Sources

- M. Praveen and B. Srivathsan, [*Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity*](https://doi.org/10.4230/LIPIcs.ICALP.2016.117), ICALP 2016, §3, proof idea of Theorem 3.4, p. 117:7. The [full version](https://arxiv.org/abs/1603.00658v2), Appendix A.3, pp. 16–17, gives the alphabet, disjuncts and proposed expression.
