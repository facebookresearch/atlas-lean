# Consistency and rates for cluster tree estimation via robust single linkage

A robust single linkage procedure estimates the cluster tree of a density consistently under regularity conditions on the density, with finite-sample guarantees that separate and connect high-density clusters once the sample is large relative to the neighbor count $k$.

**Theorem (Chaudhuri–Dasgupta–Kpotufe–von Luxburg).** Let $d\ge1$, let $f$ be a density supported on $\mathcal X\subseteq\mathbb R^d$, and for $Z\subset\mathbb R^d$ write $Z_\sigma=\{y:\inf_{z\in Z}\|y-z\|\le\sigma\}$. Subsets $A,A'\subset\mathcal X$ are $(\sigma,\epsilon)$-separated if there is $S\subset\mathbb R^d$ such that every path in $\mathbb R^d$ from $A$ to $A'$ meets $S$ and $\sup_{x\in S_\sigma}f(x)<(1-\epsilon)\inf_{x\in A_\sigma\cup A'_\sigma}f(x)$. Robust single linkage (Algorithm 1 of the source) on a sample $\mathbb X_n$ of $n$ i.i.d. points with density $f$ builds, for each $r>0$, the graph $G_r$ on the points whose $k$-th nearest neighbor is within distance $r$, joining two such points when they are within distance $\alpha r$. There is an absolute constant $C$ such that, for any $0<\delta\le\frac12$ and $0<\epsilon<1$, if

$$
\sqrt2\le\alpha\le2\qquad\text{and}\qquad k\ge C\,\frac{d\log n}{\epsilon^2}\,\log^2\frac1\delta,
$$

then there is a mapping $r:[0,\infty)\to[0,\infty)$ such that, with probability at least $1-\delta$, simultaneously for every pair of connected sets $A,A'\subset\mathcal X$ that are $(\sigma,\epsilon)$-separated for some $\sigma>0$, with $\lambda=\inf_{x\in A_\sigma\cup A'_\sigma}f(x)$, whenever

$$
n\ge\frac{k}{v_d(\sigma/2)^d\lambda}\Big(1+\frac\epsilon2\Big)
$$

($v_d$ the volume of the unit ball; paths outside $\mathcal X$ count for the separation, because two samples can be joined across a gap in $\mathcal X$ that is shorter than $\alpha r$): (1) $A\cap\mathbb X_n$ is disconnected from $A'\cap\mathbb X_n$ in $G_{r(\lambda)}$, and (2) $A\cap\mathbb X_n$ and $A'\cap\mathbb X_n$ are each connected in $G_{r(\lambda)}$. The second display bounds $k$ from above: it requires $k\le n\,v_d(\sigma/2)^d\lambda/(1+\epsilon/2)$, so the neighbor count must stay below the expected number of points in a ball of radius $\sigma/2$ at density $\lambda$. In particular, under regularity conditions on $f$, the procedure is consistent in Hartigan's sense, and a lower bound shows the sample size is nearly optimal.

## Expansion

Define $r(\lambda)$ by $v_dr^d\lambda=k/n+C_\delta\sqrt{kd\log n}/n$, so that, by uniform VC bounds for balls, points of $A_{\sigma-r}$ have at least $k$ neighbors within $r(\lambda)$ while points of $S_{\sigma-r}$ have fewer. The condition relating $n$, $k$, $\sigma$ and $\lambda$ ensures $r(\lambda)\le\sigma/2$. Separation: with $\alpha\le2$, the segment of an edge of length at most $\alpha r\le2r$ between the two sides meets $S$, so one of its endpoints would be a retained point within distance $r$ of $S$; since $r\le\sigma/2$, this point lies in $S_{\sigma-r}$, where no point is retained. Connectedness: with $\alpha\ge\sqrt2$, a continuum-percolation argument shows that every half-ball of radius $r$ inside $A_\sigma$ contains a sample point, chaining retained points along any path in $A$.

## Depends on

- [Single-linkage ultrametric](../single-linkage-hierarchical-clustering/sl-dist.md)

## Proof depends on

- [Single-linkage ultrametric](../single-linkage-hierarchical-clustering/sl-dist.md)

## Sources

- K. Chaudhuri, S. Dasgupta, S. Kpotufe and U. von Luxburg, *Consistent procedures for cluster tree estimation and pruning*, IEEE Transactions on Information Theory 60(12) (2014), Definitions 3.1–3.2 and Theorem 3.3 (robust single linkage), with lower bounds in Section 6. <https://doi.org/10.1109/TIT.2014.2361055>
