# First occurrences in decreasing parking functions correspond to peaks

In the usual
Dyck path encoding of a weakly decreasing parking function, car `i` is the first to prefer `j`
exactly when the path has an Up step followed by a Down step at the row for `i` and column `j`.
The initial height of this peak is the number of earlier Up steps minus the number of earlier
Down steps.

## Sources

- Butler et al., *Lucky Cars and Lucky Spots in Parking Functions*, JIS 29 (2026), Article 26.1.1, Equation (2).
