# Coordinate storage for a count matrix

In Matrix Market’s general integer coordinate format, the size line gives the number of rows, the number of columns and the number of stored entries. Each data line gives a one-based row index, a one-based column index and the integer value at that position. Only nonzero entries are provided, each coordinate once, so the number of stored entries is the number of nonzero entries. For a count layer, the stored values are therefore positive integers.

## Sources

- NIST Matrix Market, [*Text File Formats*, “Matrix Market Exchange Formats,” coordinate format](https://math.nist.gov/MatrixMarket/formats.html#MMformat); see the size line and the description of the row, column and value records. The corresponding specification is Boisvert, Pozo and Remington, *The Matrix Market Exchange Formats: Initial Design*, NISTIR 5935 (1996).
