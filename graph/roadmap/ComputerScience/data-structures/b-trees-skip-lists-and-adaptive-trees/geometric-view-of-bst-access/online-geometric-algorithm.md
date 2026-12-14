# Online arborally satisfying algorithms

For a number of keys $n$ and an access sequence $X = (x_1, \dots, x_m)$ of keys in $\{1, \dots, n\}$, let $P(X) = \{(x_t, t) : 1 \le t \le m\}$. An _online arborally satisfying algorithm_ processes the rows of $P(X)$ in increasing time order and, after seeing $(x_t, t)$ but not later accesses, adds a finite set of points in row $t$ with unrestricted keys, so that the union of all rows added so far, together with $P(X)$ restricted to times $\le t$, is arborally satisfied. The points of $P(X)$ use one-based keys and times. Its cost on $X$ is the number of points in $P(X)$ together with all points added.

## Expansion

Statement prerequisites:

- [Arborally satisfied point sets](arborally-satisfied-set.md)

## Sources

- Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane, Mihai Pătraşcu, "The Geometry of Binary Search Trees", SODA (2009).
