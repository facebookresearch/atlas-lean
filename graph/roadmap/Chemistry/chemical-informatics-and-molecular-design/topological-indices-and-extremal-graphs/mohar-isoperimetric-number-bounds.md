# Mohar Spectral Bounds on the Isoperimetric Number

For a connected graph with maximum degree $\Delta$ and algebraic connectivity $\mu_2$, the edge isoperimetric number satisfies $\mu_2/2\le i(G)$, and $i(G)\le\sqrt{\mu_2(2\Delta-\mu_2)}$ whenever $G$ is neither $K_2$ nor $K_3$.

Let $G=(V,E)$ be a finite simple connected graph on $n\ge 2$ vertices with maximum degree $\Delta$, and let $\mu_2$ be the second smallest eigenvalue of its Laplacian $L=D-A$. For $S\subseteq V$ let $\partial S$ be the set of edges with exactly one endpoint in $S$. The edge isoperimetric number is

$$
i(G)=\min\left\lbrace\frac{|\partial S|}{|S|} : S\subseteq V,\ 1\le|S|\le\frac{n}{2}\right\rbrace .
$$

Then $\mu_2/2\le i(G)$. If in addition $G$ is not isomorphic to $K_2$ or $K_3$, then $0\le\mu_2\le 2\Delta$ and

$$
i(G)\le\sqrt{\mu_2\left(2\Delta-\mu_2\right)} .
$$

## Context
The isoperimetric number measures the worst bottleneck of a network, and these Cheeger-type inequalities let one bound it from the spectral gap of the Laplacian. They are a discrete counterpart of the Cheeger and Buser inequalities for manifolds.

## Depends on
None.

## Proof depends on
None.

## Expansion
For the lower bound, take $S$ attaining $i(G)$ and the test vector $x=\mathbf{1}_S-(|S|/n)\mathbf{1}$, which is orthogonal to $\mathbf{1}$; then $x^{\top}Lx=|\partial S|$ and $x^{\top}x=|S|(n-|S|)/n$, so $\mu_2\le n|\partial S|/(|S|(n-|S|))\le 2|\partial S|/|S|$ because $n-|S|\ge n/2$. For the upper bound, take a Fiedler vector, keep its positive part $g$ after choosing the sign so that $g$ is supported on at most $n/2$ vertices, and apply the level-set (co-area) inequality $\sum_{uv\in E}|g_u^2-g_v^2|\ge i(G)\sum_v g_v^2$; Cauchy-Schwarz bounds the left side by the product of $\left(\sum_{uv}(g_u-g_v)^2\right)^{1/2}$ and $\left(\sum_{uv}(g_u+g_v)^2\right)^{1/2}$, which are controlled by $\mu_2$ and by $2\Delta-\mu_2$ respectively. The exclusion of $K_2$ and $K_3$ handles the small cases where the support condition and the floor in $n/2$ interact; the inequality $\mu_2\le 2\Delta$ follows from $\mu_2\le n\delta/(n-1)\le 2\Delta$. Prerequisites include Rayleigh quotients, the co-area identity for level sets of a nonnegative vertex function, the Cauchy-Schwarz inequality over edges, and the eigenvector inequality for the positive part of a Fiedler vector.

## Sources
- B. Mohar, Isoperimetric numbers of graphs, Journal of Combinatorial Theory Series B 47 (1989) 274-291. [doi:10.1016/0095-8956(89)90029-4](https://doi.org/10.1016/0095-8956%2889%2990029-4)
