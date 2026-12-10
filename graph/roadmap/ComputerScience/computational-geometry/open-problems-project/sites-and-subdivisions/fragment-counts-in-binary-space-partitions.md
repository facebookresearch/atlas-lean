# Fragment counts in binary space partitions

**Question as posed (TOPP 14).** Recursively cut planar cells by lines to separate $n$ pairwise disjoint segments, splitting segments into fragments where necessary. Can every such input be partitioned with $o(n\log n)$ size?

**Published result.** Tóth gives a construction of size $O(n\log n/\log\log n)$, matching in order of growth his earlier lower bound $\Omega(n\log n/\log\log n)$.

## Depends on

Disjoint straight segments, successive line cuts and the resulting segment fragments.

## Proof depends on

The question does not assume an answer.

## Expansion

Count the fragments made by splitting lines separately from the height of the partition tree; TOPP also asks about imposing logarithmic height.

## Sources

- [The Open Problems Project, problem 14](https://topp.openproblem.net/p14).
- [Binary Plane Partitions for Disjoint Line Segments](https://doi.org/10.1007/s00454-011-9341-0).
- [A Note on Binary Plane Partitions](https://doi.org/10.1007/s00454-003-2921-x).
