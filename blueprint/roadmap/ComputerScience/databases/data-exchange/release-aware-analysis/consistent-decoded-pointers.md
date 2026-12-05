# Consistency of decoded source pointers

A finite input is consistent when nothing fails to decode and an occasion key determines exactly one payload among the rows that actually occurred. Repeating a pointer does not change either test.

Fix a [release decoder](release-dictionary-decoding.md) $D$ and a finite list $S$ of source pointers. Define $\operatorname{Consistent}(D,S)$ as the conjunction of two clauses:

1. For each $s\in S$ there exist an occasion $o$, unit $u$ and cell $v$ with $D(s)=(o,u,v)$ a success.
2. For all $s,s'\in S$ and successful decodes $D(s)=(o,u,v)$ and $D(s')=(o,u',v')$ with the same occasion, $(u,v)=(u',v')$.

Cell equality is tagged: missing differs from every known count. The second clause is a [functional dependency](../../functional-dependencies/holds-in.md) on the relation of successful decodes; it cannot detect a decode error by itself. The empty list satisfies both clauses.

## Test the clauses separately

A singleton whose dictionary lookup fails violates only the first clause. Two successful decodes at the same occasion, one missing and one known zero on the same unit, violate only the second. Equal payloads at different occasions are allowed. Membership rather than list position occurs in both clauses, so replacing a list by a permutation or replaying an existing pointer leaves the predicate unchanged.

## Depends on

- [Decoding a row with its release dictionary](release-dictionary-decoding.md)
- [A functional dependency holds in a relation](../../functional-dependencies/holds-in.md)

## Proof depends on

None.

## Sources

- [Abiteboul, Hull and Vianu, *Foundations of Databases*, §8.2, Definition 8.2.1](https://webdam.di.ens.fr/Alice/pdfs/Chapter-8.pdf): take occasion as determinant and unit and cell as dependents. Here the compared components retain their types; in a common value domain the attributes can be tagged.
- [W3C, *Model for Tabular Data and Metadata on the Web* (2015), §§6.4 and 6.6](https://www.w3.org/TR/2015/REC-tabular-data-model-20151217/): conversion and validation of cells and rows are distinct from comparing successfully decoded values. Rejecting any failed decode is the stated input contract.
