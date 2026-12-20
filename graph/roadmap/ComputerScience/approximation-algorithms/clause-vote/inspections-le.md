# The immediate-vote scans take at most three clause inspections per variable and clause

On a list of $m$ clauses and a scan of $k$ variables the three passes make at most $3km$ literal
membership tests. This bound holds also with empty clauses, repeated clauses, or repeated scan
indices; it counts list inspections, not bit operations.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 18.6, p. 355, <https://theory.cs.princeton.edu/complexity/book.pdf>. The finite operation bound for the source's polynomial-time construction follows from the shrinking list of clauses.
