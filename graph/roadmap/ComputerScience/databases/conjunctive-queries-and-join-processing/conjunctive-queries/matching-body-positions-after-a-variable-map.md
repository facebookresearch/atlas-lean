# Matching body positions after a variable map

Consider two constant-free conjunctive queries without inequalities over a common schema. Write their bodies as lists $A_1,\ldots,A_m$ and $B_1,\ldots,B_n$. Let $h$ map the variables of the first query to those of the second. Write $h(A_i)$ for the atom obtained by applying $h$ to each argument in order, keeping its relation symbol.

There is a bijection $p:\{1,\ldots,m\}\to\{1,\ldots,n\}$ with $h(A_i)=B_{p(i)}$ for every $i$ if and only if for each atom $C$ over the target variables,

$$
|\{i:h(A_i)=C\}|=|\{j:B_j=C\}|.
$$

This compares counts **after** applying $h$, even if distinct atoms become equal. There is no head condition here. For two empty bodies the empty matching works.

## Depends on

- [CQ](conjunctive-queries-and-the-chandra-merlin-theor/cq.md), for conjunctive queries without constants
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [A type of multiset occurrences](../../../../SetTheory/lists-and-multisets/multiplicities-and-repetitions-in-multisets/a-type-of-multiset-occurrences/a-type-of-multiset-occurrences.md)

## Proof depends on

- [Counting finite types by a bijection](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-using-a-bijection.md)
- [Indexing a finite type by its cardinal](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/indexing-a-finite-type-by-its-cardinal/indexing-a-finite-type-by-its-cardinal.md)

## Expansion

Partition the position sets by their resulting atom. Match the indices within each pair of equal-sized parts, and for the converse restrict the matching to those parts.

## Sources

Derived here. For the query convention see S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, p. 65.
