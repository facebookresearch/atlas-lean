# Renaming SPARQL variables

Fix a SPARQL filter fragment. A swap of indices $i,j$ exchanges variables
$i$ and $j$ wherever they occur, including in tests. Equal indices give the
identity. Swaps leave IRIs, literals and all constructors unchanged.

There is a primitive recursive function of a pattern code and a finite
list of swaps that returns the code of the renamed pattern in the same
fragment. Apply the swaps in list order, with the empty list acting as
the identity. Return zero for an invalid pattern code.

With $\pi$ and $N$ from the input codes, encode a swap by $\pi(i,j)$,
the empty list by zero and a list with head code $h$ and tail code $t$
by $N(h,t)$.

## Depends on

- [Input codes for the Downward Algebra and SPARQL](../input-codes.md)
- [SPARQL patterns and filter fragments](../pattern-syntax.md)

## Proof depends on

- [Syntax constructors and case analysis](constructors-and-cases.md)

## Expansion

Check that every variable occurrence is renamed consistently, especially
when a variable occurs only in a test. Verify that the permutation preserves
the distinctness required for variable nonequality and fixes constants
even when their indices coincide with swapped indices.

## Sources

The result is derived here from the linked syntax and coding conventions.
