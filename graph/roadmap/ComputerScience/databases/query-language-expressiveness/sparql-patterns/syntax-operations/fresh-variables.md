# Fresh variables for SPARQL patterns

Fix a SPARQL filter fragment. Given finite lists of pattern codes and
variable indices, let $S$ consist of the listed indices and the indices of
all variables in the patterns, including occurrences in filter tests. Set
$m=0$ if $S$ is empty and $m=1+\max S$ otherwise.

There is a primitive recursive operation that, given these lists and a
natural number $k$, returns $S$ in increasing order without repetitions
and the list of indices $m+i$ for $0\le i < k$. The second list gives $k$
pairwise distinct variables outside $S$. It is empty for $k=0$. Taking
the pattern list empty allows any finite set of forbidden variables.

Use the input pairing convention, with zero for the empty list and
$N(h,t)$ for a list with head $h$ and tail code $t$. Return a success
bit and the two list codes. For an invalid pattern return zero in all
three fields.

## Depends on

- [Input codes for the Downward Algebra and SPARQL](../input-codes.md)
- [SPARQL patterns and filter fragments](../pattern-syntax.md)

## Proof depends on

- [Syntax constructors and case analysis](constructors-and-cases.md)

## Expansion

Check variable collection at every triple and test position. Verify the
bound for fresh indices with empty lists and repeated names, including
the choice of six auxiliary variables for endpoint tests.

## Sources

The result is derived here from the linked syntax and coding conventions.
