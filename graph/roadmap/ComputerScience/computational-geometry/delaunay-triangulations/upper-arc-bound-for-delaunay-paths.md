# Upper-arc bound for Delaunay path lengths

Let $S$ be a finite set of at least three points in the plane, not all collinear, with no four points cocircular, and let $p,q\in S$ be distinct. Write $\delta_{DT(S)}(p,q)$ for the Euclidean-weighted shortest-path length between $p$ and $q$ in the Delaunay triangulation. Let $L$ be the line through $p$ and $q$, oriented horizontally with $p$ to the left of $q$. Let $C$ be a circle through $p$ and $q$, with radius $r$, and let $\theta$ be the central angle subtended by the upper arc of $C$ from $p$ to $q$. If no point of $S$ lies inside $C$ below $L$, then

$$\delta_{DT(S)}(p,q) \le r\theta,$$

where $r\theta$ is the length of that upper arc.

## Depends on

- [Delaunay triangulation](delaunay-triangulation.md)
- [Existence and uniqueness of the Delaunay triangulation](existence-and-uniqueness-of-the-delaunay-triangulation.md)

## Sources

- J. Mark Keil and Carl A. Gutwin, [“Classes of Graphs Which Approximate the Complete Euclidean Graph”](https://link.springer.com/content/pdf/10.1007/BF02187821.pdf), *Discrete & Computational Geometry* 7 (1992), 13–28: §2, Lemma 1, pp. 15–18 (the upper-arc bound for a Delaunay shortest path).
