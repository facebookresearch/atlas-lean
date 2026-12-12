# Balanced polygon-cutting theorem

Let $P$ be a simple polygon with $N$ vertices, each assigned weight $0$ or $1$, and let $C$ be the total weight. If the vertices have been sorted along an axis, then in $O(N)$ time one can find two vertices $a,b$ such that the segment $ab$ lies entirely inside $P$ and partitions it into two polygons, each of total weight at most $2C/3$.

## Depends on

- [Simple polygons](simple-polygons.md)

## Sources

- B. Chazelle, [“A Theorem on Polygon Cutting with Applications”](https://wpcms.computer.org/csdl/proceedings-article/sfcs/1982/04568409/12OmNvSbBqS), *23rd Annual Symposium on Foundations of Computer Science* (1982), 339–349: abstract (the weighted $2C/3$ cut, linear time after axis sorting).
