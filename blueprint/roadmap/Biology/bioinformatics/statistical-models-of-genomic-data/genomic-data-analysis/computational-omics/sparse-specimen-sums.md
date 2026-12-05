# Sparse and dense specimen sums agree

Omitting true zero counts changes the storage of a table, not the counts contributing to a specimen total. Omitting an unmeasured value would be a different operation.

Let $C$ be an $n\times m$ natural-count matrix with a specimen map $s$ on its rows. Retain its shape and row and column labels. Encode it as triples $(i,j,C_{ij})$, exactly once for each nonzero entry and nowhere else. Decode coordinate $(i,j)$ by its stored value if present, zero otherwise. For all in-range coordinates the decoded table equals $C$. For every specimen $u$ and column $j$, the sum of stored values with $s(i)=u$ and column $j$ equals the dense sum $B_{uj}$.

## Idea and exercise

Split on whether the entry is zero. A missing zero contributes nothing to the sum; every positive contribution occurs once on either side. This also covers an all-zero row or column, whose existence is recorded by the shape. In a two-row, three-column table with rows $(2,0,0),(0,3,0)$ belonging to one specimen, the one-based triples are $(1,1,2),(2,2,3)$; both calculations give $(2,3,0)$. Duplicate the first triple and an accumulator reports $4$ instead of $2$. Forget the declared shape and the trailing zero column disappears. These are errors for this encoding, not claims about how every sparse file reader treats duplicates.

## Depends on

- [Pooling counts within a specimen](specimen-counts.md)

## Proof depends on

- [Pooling counts within a specimen](specimen-counts.md)

## Sources

Boisvert, Pozo and Remington, [*The Matrix Market Exchange Formats*, NISTIR 5935 (1996), Matrix Market coordinate format](https://math.nist.gov/MatrixMarket/formats.html#MMformat): dimensions and explicitly indexed nonzero values, here restricted to an integer, general matrix with a unique record per nonzero. The round trip is the pointwise meaning of this encoding, not a claim about a particular file reader. For the grouping identity write $M_{ui}=1$ when $s(i)=u$ and zero otherwise. Squair et al., [Methods, “Differential expression analysis methods”](https://doi.org/10.1038/s41467-021-25960-2), express aggregation as matrix multiplication. By Axler, [*Linear Algebra Done Right*, 4th ed., §3C, Definition 3.41](https://linear.axler.net/LADR4e.pdf), the $(u,j)$ entry of $MC$ sums $M_{ui} C_{ij}$ over rows. Dropping zero terms leaves exactly the stored values in that specimen and column.
