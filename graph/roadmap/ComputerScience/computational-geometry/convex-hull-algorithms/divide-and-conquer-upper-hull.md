# Divide-and-conquer upper hull

Write $\mathrm{Orient}(p, q, r)$ for twice the signed area of the triangle $p, q, r$, positive when $p, q, r$ make a counterclockwise (left) turn. Running time is counted in the model that charges one unit per orientation test and per point or hull vertex visited, $n \lceil \log_2 n \rceil$ for the initial sort of $n$ points, and $n$ for each split.

1. Let $P'$ and $P''$ be finite lists of points of $\mathbb{R}^2$, every $x$-coordinate in $P'$ smaller than every $x$-coordinate in $P''$, with distinct $x$-coordinates and no three of their points on a line, and let $H'$ and $H''$ be upper hull chains of $P'$ and $P''$. Start from the rightmost vertex $p'$ of $H'$ and the leftmost vertex $p''$ of $H''$ and repeat, until neither $p'$ nor $p''$ moves, the two walks: advance $p''$ while $\mathrm{Orient}(p', p'', q'') \ge 0$ for its successor $q''$, then retreat $p'$ while $\mathrm{Orient}(p'', p', q') \le 0$ for its predecessor $q'$. At the end, $\mathrm{Orient}(p', p'', q'') < 0$ for the successor $q''$ of $p''$ and $\mathrm{Orient}(p'', p', q') > 0$ for the predecessor $q'$ of $p'$, whenever these exist; every point of $P'$ and $P''$ lies on or below the line $p'p''$; the vertices of $H'$ up to $p'$ followed by the vertices of $H''$ from $p''$ form an upper hull chain of $P'$ and $P''$ together; the search uses at most $4(|H'| + |H''|)$ orientation tests, and the merge takes at most $6(|H'| + |H''|)$ time.
2. Let $P$ be a nonempty list of $n$ points of $\mathbb{R}^2$ with distinct $x$-coordinates and no three on a line. The divide-and-conquer algorithm sorts $P$ by $x$-coordinate; on at most three points it uses brute force, and otherwise it splits after the first $\lfloor n/2 \rfloor$ points, recurses on both halves and merges the two chains as in 1. It returns an upper hull chain of $P$ using at most $4 n \lceil \log_2 n \rceil + n$ orientation tests, and its running time is at most $8 n \lceil \log_2 n \rceil + 8 n$.
3. On the empty input it returns the empty chain with no orientation test, in running time $0$.
4. A nonempty list of at most two points with strictly increasing $x$-coordinates is an upper hull chain of itself.
5. For a list of $n \ge 4$ points with strictly increasing $x$-coordinates and no three on a line, the two halves have $\lfloor n/2 \rfloor$ and $n - \lfloor n/2 \rfloor$ points, and the running time of the recursion on the list is at most the sum of its running times on the two halves plus $7n$.

## Expansion

Statement prerequisites:

- [Convex hull of a finite planar point set](convex-hull-of-a-finite-planar-point-set.md)
- [Direction of three points](../orientation-and-segment-intersection-tests/direction.md)

## Remarks

The source's claims beyond the statement above.

- "As with Graham’s scan, we will focus just on computing the upper hull, and the lower hull will be computed symmetrically." (Mount, Lecture 2, "Convex Hull by Divide-and-Conquer")

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 2, "Convex Hull by Divide-and-Conquer" and "Computing the upper tangent" (procedure UpperTangent, which repeats both walks until neither condition holds; its Orient is positive for counterclockwise turns). The source does not prove the explicit bounds in 1, 2 and 5, which are for the running-time model above, nor 3 and 4.
