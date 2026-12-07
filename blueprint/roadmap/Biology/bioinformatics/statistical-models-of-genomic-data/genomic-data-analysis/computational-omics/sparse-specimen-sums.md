# Coordinate storage for a count matrix

In Matrix Market’s general integer coordinate format, the size line gives the number of rows, the number of columns and the number of stored entries. Each data line gives a one-based row index, a one-based column index and the integer value at that position. Only nonzero entries need to be listed. For a count layer, the values are nonnegative integers.

## Expansion

**Derived exercise: does sparse aggregation agree with the dense reference?** Fix an $n\times m$ count matrix $C$ and keep its shape and ordered row and feature labels. For this exercise store **exactly one** triple $(i,j,C_{ij})$ for every nonzero coordinate and nothing else. Treat a coordinate without a record as zero, not as an unmeasured value. This is our encoding convention, not a claim about how arbitrary files or readers handle duplicate records.

First show that decoding this encoding returns $C$ at every in-range coordinate: if $C_{ij}=0$ the default applies, and otherwise the unique stored value is $C_{ij}$. Next give each row a specimen key $s(i)$. For each specimen $u$ and feature $j$, compare the sum of matching triples with the [dense specimen sum](specimen-counts.md). The positive summands occur once on either side; dropping the zero summands changes nothing. These two conclusions are consequences to derive from the encoding, not clauses in the file specification.

For rows $(2,0,0),(0,3,0)$ in one specimen, the records are $(1,1,2),(2,2,3)$. Both calculations give $(2,3,0)$. Duplicate the first record and an accumulator returns $4$ in the first column instead of $2$. Forget the shape and the trailing all-zero column cannot be recovered.

## Depends on

None.

## Proof depends on

None (format definition).

## Sources

- NIST Matrix Market, [*Text File Formats*, “Matrix Market Exchange Formats,” coordinate format](https://math.nist.gov/MatrixMarket/formats.html#MMformat); see the size line and the description of the row, column and value records. The corresponding specification is Boisvert, Pozo and Remington, *The Matrix Market Exchange Formats: Initial Design*, NISTIR 5935 (1996).
- For the exercise, Squair et al., [Methods, “Differential expression analysis methods”](https://doi.org/10.1038/s41467-021-25960-2), use matrix multiplication to aggregate measured counts. The entry formula for the product is Axler, [*Linear Algebra Done Right*, 4th ed., §3C, Definition 3.41](https://linear.axler.net/LADR4e.pdf). Neither source asserts the round trip for our encoding.
