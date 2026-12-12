# Smoothed polynomial complexity of the k-means method

If each input point in the unit cube is perturbed by independent Gaussian noise of standard deviation $\sigma\in(0,1]$, Lloyd's k-means method runs in expected polynomial time.

**Theorem (Arthur–Manthey–Röglin).** The k-means method on a nonempty finite set $\mathcal X\subset\mathbb R^d$ with $k\ge1$ clusters proceeds as follows: (1) choose initial centers $c_1,\dots,c_k\in\mathbb R^d$ arbitrarily; (2) assign each $x\in\mathcal X$ to the cluster $C_i$ whose center is closest to $x$, breaking ties by a fixed deterministic rule (for example, the smallest index $i$); (3) remove every cluster that received no points, and set each remaining center to the centroid $c_i=|C_i|^{-1}\sum_{x\in C_i}x$; (4) if a cluster or center changed, return to (2), otherwise stop. An iteration is one execution of (2) followed by (3). Fix $0<\sigma\le1$ and an arbitrary set $\mathcal X'\subseteq[0,1]^d$ of $n$ points, and let $\mathcal X$ be obtained by perturbing each point of $\mathcal X'$ independently by $N(0,\sigma^2I_d)$. Then, for every initialization (coincident initial centers allowed, ties resolved by the fixed rule), the expected number of iterations of the k-means method on $\mathcal X$ is bounded by a polynomial in $n$ and $1/\sigma$. Thus the smoothed running time of the k-means method is polynomial, in contrast with its exponential worst case.

## Expansion

Define the potential $\sum_{x}\|x-c(x)\|^2$. Each assignment step and each centroid step does not increase it (removal of empty clusters keeps this true), and it strictly decreases whenever a centroid moves; bound it by a polynomial after one iteration with high probability. Show that, except on an event of small probability, every sequence of a bounded number of consecutive iterations after the first, each of which changes the clustering, decreases the potential by an inverse-polynomial amount (the terminal iteration, in which nothing changes, is excluded; for $k=1$ it is the second one), using anti-concentration of the Gaussian perturbations; reduce the union bound over clusterings by grouping iterations into transition blueprints. The restriction $\sigma\le1$ is without loss of generality: for $\sigma>1$ divide all points and centers by $\sigma$ and apply the case $\sigma=1$ to the points of $[0,1/\sigma]^d\subseteq[0,1]^d$. If ties are broken by the smallest index, the division changes neither the assignments nor the number of iterations. Any other fixed rule has to be carried along: apply it to the points and centers multiplied by $\sigma$ again.

## Depends on

- [One round of Lloyd's algorithm never increases the cost](../k-means-clustering/cost-lloyd-le.md)

## Proof depends on

- [One round of Lloyd's algorithm never increases the cost](../k-means-clustering/cost-lloyd-le.md)

## Sources

- D. Arthur, B. Manthey and H. Röglin, *Smoothed analysis of the k-means method*, Journal of the ACM 58(5) (2011), Section 1.1 (the method and its empty-cluster convention) and Theorem 1.1. <https://doi.org/10.1145/2027216.2027217>
