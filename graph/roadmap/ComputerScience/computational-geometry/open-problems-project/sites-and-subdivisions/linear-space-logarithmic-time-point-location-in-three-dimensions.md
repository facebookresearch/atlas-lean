# Linear-space logarithmic-time point location in three dimensions

Is there a data structure that, for every [three-dimensional subdivision](point-location-in-a-three-dimensional-subdivision.md) of size $n$, uses $O(n)$ space and answers every point-location query in $O(\log n)$ time?

The space counts all the storage of the structure and the query time is worst case, and a query point on the boundary of a cell must be answered by the facet, edge or vertex containing it, as on the linked page. Like the source, the question fixes no model of computation.

## Depends on

- [Point location in a three-dimensional subdivision](point-location-in-a-three-dimensional-subdivision.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed reads: "Is there an $O(n)$-space data structure that supports $O(\log n)$-time point-location queries in a three-dimensional subdivision of $n$ faces?" Its status is "Open", and "Currently $O(n \log n)$ space and $O(\log^2 n)$ queries are achievable" (TOPP 13, Statement, Status/Conjectures, and Partial and Related Results). Snoeyink writes: "In higher dimensions, known point location methods do not achieve both linear space and logarithmic query time." For a subdivision of three-space into polyhedra swept by a plane, "Using node-copying to make the structures persistent gives an $O(n \log n)$ space structure that can answer queries in $O(\log^2 n)$ time." (Section 38.6).

## Sources

- [The Open Problems Project, problem 13](https://topp.openproblem.net/p13), source file `Problems/P.000013` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- J. Snoeyink, "Point location", Chapter 38 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap38.pdf>: Section 38.6.
