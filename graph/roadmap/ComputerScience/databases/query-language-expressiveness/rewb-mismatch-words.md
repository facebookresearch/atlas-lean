# Mismatches in the test words for iterated bindings

For $i,n\geq 1$, use distinct letters $a_1,b_1,\ldots,a_i,b_i$ and data values $d_{j,k}$ distinct for distinct index pairs. Write $(a,d)$ for one letter with its datum. The word $u_{1,n}$ is the concatenation, in order for $k=1,\ldots,n^2$, of the blocks

$$
(a_1,d_{1,k})(b_1,d_{1,k}).
$$

For $i\geq 2$, the word $u_{i,n}$ is the concatenation, in the same order, of the blocks

$$
(a_i,d_{i,k})\;u_{i-1,n}\;(b_i,d_{i,k}).
$$

The set $\mathrm{Mismatch}_{i,n}$ consists of the words obtained from $u_{i,n}$ by changing data values but not letters, subject to this condition: for some $1\leq j\leq i$, an $a_j$ and a later $b_j$ have different data values, and there is no $b_j$ strictly between these two positions.

## Expansion

The recursive test word and the predicate on its modified data are separate ingredients: the former fixes the letter sequence, while the latter singles out a pair of positions in that sequence.

## Depends on

- [Data words and the letters of the binding hierarchy](regular-expressions-with-binding-and-levels.md)

## Proof depends on

None (definition).

## Sources

- M. Praveen and B. Srivathsan, [*Nesting Depth of Operators in Graph Database Queries: Expressiveness vs. Evaluation Complexity*](https://doi.org/10.4230/LIPIcs.ICALP.2016.117), ICALP 2016, §3, pp. 117:5–117:6, the definitions of $u_{i,n}$ and $\mathrm{Mismatch}_{i,n}$ immediately before Lemma 3.2.
