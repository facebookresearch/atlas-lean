# Palacios Extremal Bounds on the Kirchhoff Index

For every connected graph on $n$ vertices the Kirchhoff index lies between $n-1$ and $(n^3-n)/6$; the lower bound is attained only by the complete graph and the upper bound only by the path.

Let $G$ be a finite simple connected graph on $n\ge 1$ vertices with Laplacian $L$ and resistance distance $\Omega(i,j)=(e_i-e_j)^{\top}L^{+}(e_i-e_j)$, the effective resistance between $i$ and $j$ when every edge has unit resistance. The Kirchhoff index is

$$
\operatorname{Kf}(G)=\sum_{1\le i<j\le n}\Omega(i,j).
$$

Then

$$
n-1\le\operatorname{Kf}(G)\le\frac{n^3-n}{6},
$$

with equality on the left if and only if $G\cong K_n$, and equality on the right if and only if $G\cong P_n$, the path on $n$ vertices. (For $n\le 2$ one has $K_n\cong P_n$ and both bounds coincide.)

## Context
The Kirchhoff index measures the overall electrical compactness of a molecular graph and coincides with a multiple of the total commute time of the simple random walk. These sharp bounds identify the complete graph and the linear chain as the extremal connected structures.

## Depends on
None.

## Proof depends on
- [Klein-Randic Resistance Distance Metric Theorem](klein-randic-resistance-distance-metric.md)

## Expansion
For the lower bound, the trace identity $\operatorname{Kf}(G)=n\sum_{k=2}^{n}1/\mu_k$ over the nonzero Laplacian eigenvalues, together with the arithmetic-harmonic mean inequality and $\sum_k\mu_k=2m\le n(n-1)$, gives $\operatorname{Kf}(G)\ge n(n-1)^2/(2m)\ge n-1$; equality forces $m=\binom{n}{2}$, i.e. $G=K_n$. For the upper bound, $\Omega\le d$ from the resistance distance metric theorem gives $\operatorname{Kf}(G)\le W(G)$; deleting edges down to a spanning tree $T$ strictly increases the Wiener index unless $G=T$, and among trees the path uniquely maximizes $W$, with $W(P_n)=\binom{n+1}{3}=(n^3-n)/6$, while $\operatorname{Kf}(P_n)=W(P_n)$ because resistance equals distance on trees. Palacios's original argument reaches the same bounds through random-walk commute times, using that the commute time between $i$ and $j$ equals $2m\,\Omega(i,j)$. Prerequisites include the spectral formula for the Kirchhoff index, the arithmetic-harmonic mean inequality, monotonicity of the Wiener index under edge deletion, and the path-maximality of the Wiener index among trees.

## Sources
- J. L. Palacios, Resistance distance in graphs and random walks, International Journal of Quantum Chemistry 81 (2001) 29-33. [DOI link](https://doi.org/10.1002/1097-461X%282001%2981%3A1%3C29%3A%3AAID-QUA6%3E3.0.CO%3B2-Y)
