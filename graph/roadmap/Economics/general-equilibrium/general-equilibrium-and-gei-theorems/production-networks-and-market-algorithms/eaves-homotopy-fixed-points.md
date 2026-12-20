# Eaves homotopy method for fixed points

Eaves introduced piecewise-linear homotopies on a triangulation of the simplex times a time interval whose mesh shrinks as time approaches one; following the resulting path of completely labeled simplices converges to fixed points of an upper semicontinuous map.

**Setting.** Let $S\subset\mathbb{R}^{n+1}$ be the standard $n$-simplex, $n\ge 1$, and $F:S\rightrightarrows S$ an upper semicontinuous correspondence with nonempty, compact, convex values. Let $\mathcal{T}$ be a triangulation of $S\times[0,1)$ such that the diameters of simplices meeting $S\times[t,1)$ tend to $0$ as $t\to 1$, and whose restriction to $S\times\{0\}$ is a triangulation of $S$. Fix $c$ in the relative interior of $S$. Assign $g(v)=c$ on the bottom and choose $g(v)\in\operatorname{relint}S$ at every other vertex $v=(x,t)$ with $\operatorname{dist}(g(v),F(x))\to0$ uniformly as $t\to1$. Extend $g$ affinely and let $H=x-g$ take values in the $n$-dimensional zero-sum hyperplane. Choose the triangulation and interior perturbations so that zeros avoid faces of dimension less than $n$ and $H$ is transverse to zero on the relative interior of every face meeting the zero set. Interior values of $g$ exclude zeros on the lateral boundary.

**Theorem (Eaves 1972).** The zero set of $H$ contains a unique piecewise-linear path starting at $(c,0)$. The path never returns to $S\times\{0\}$, is followed by finitely many pivots through any compact part $S\times[0,t]$, and satisfies $t\to 1$ along it. Every limit point $x^*$ of its projection to $S$ as $t\to 1$ satisfies

$$
x^*\in F(x^*).
$$

## Expansion

- Regularity makes the zero set of $H$ a disjoint union of piecewise-linear arcs and loops, with endpoints only on $S\times\{0\}$.
- At $t=0$, $H(x,0)=x-c$ has the unique zero $c$, so exactly one arc starts there and no other arc touches $S\times\{0\}$.
- Each slab $S\times[0,t]$ meets finitely many simplices, so the arc leaves every slab and $t\to 1$.
- Shrinking mesh, upper semicontinuity and convexity of values show that limits of $g$ lie in $F(x^*)$, hence $x^*\in F(x^*)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Eaves, B. C. (1972). [Homotopies for computation of fixed points, *Mathematical Programming* 3, 1-22](https://doi.org/10.1007/bf01584975).
