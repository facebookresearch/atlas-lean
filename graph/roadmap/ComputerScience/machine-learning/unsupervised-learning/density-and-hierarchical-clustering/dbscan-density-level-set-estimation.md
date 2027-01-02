# DBSCAN estimation of density-level components and removal of false clusters

DBSCAN with tuned parameters estimates each connected component of a density level set on a manifold in Hausdorff distance, at near-minimax rates when the density leaves the level at order at most one. A second DBSCAN pass removes false clusters, so that every returned cluster matches a true component.

**Setting.** Let $M\subseteq\mathbb R^D$ be a smooth compact Riemannian manifold without boundary, of dimension $d\ge1$, with bounded volume and condition number $1/\tau$, that is, reach at least $\tau>0$. Let $X_1,\dots,X_n$, $n\ge2$, be independent samples from a distribution $F$ on $M$ with a continuous bounded density $f$ with respect to the Riemannian volume of $M$, which is not normalized to total mass $1$. Distances are Euclidean, $d(x,C)=\inf_{c\in C}\|x-c\|$, and $C^{\oplus r}=\{x\in M:d(x,C)\le r\}$. Fix a level $\lambda>0$ and let $\mathcal C_\lambda$ be the set of connected components of $\{x\in M:f(x)\ge\lambda\}$.

**DBSCAN.** Let $k\ge1$ be an integer (the parameter minPts) and $\varepsilon>0$. A sample is a *core point* if the closed ball of radius $\varepsilon$ around it contains at least $k$ samples, itself included. The clusters of DBSCAN$(k,\varepsilon)$ are the connected components of the graph on the core points in which two core points are joined when their distance is at most $\varepsilon$. The usual algorithm also adds to a cluster the other samples within $\varepsilon$ of one of its core points (border points); the bounds below hold with and without them.

**Separation conditions.** Assume that there are $\check C_\beta,\hat C_\beta,\beta,r_s,r_c>0$ and $0<\lambda_0<\lambda$ such that for every $C\in\mathcal C_\lambda$:

- $C^{\oplus r_c}$ lies in a connected component $A_C$ of $M_{\lambda_0}=\{x\in M:f(x)\ge\lambda_0\}$ that meets no other element of $\mathcal C_\lambda$;
- (valley) some set $S_C\subseteq M$ meets every path in $M$ from $A_C$ to $M_{\lambda_0}\setminus A_C$, and the supremum of $f$ over the points of $M$ within distance $r_s$ of $S_C$ is smaller than the infimum of $f$ over $M_{\lambda_0}$;
- (regularity at the boundary) $\check C_\beta d(x,C)^\beta\le\lambda-f(x)\le\hat C_\beta d(x,C)^\beta$ for $x\in C^{\oplus r_c}\setminus C$.

Let $X_C$ be the set of points of $M$ that some path in $M$ avoiding $S_C$ joins to a point of $C$. This is the region that the valley isolates from the other components.

**Parameters.** For $0<\delta<1$ let $C_{\delta,n}=C_0\log(2/\delta)\sqrt{d\log n}$, where $C_0$ is the universal constant of the uniform ball bounds in the Expansion. Let $v_d$ be the volume of the unit ball in $\mathbb R^d$ and $\beta'=\min\{1,\beta\}$. Let $k$ satisfy

$$
K_l(\log n)^2\le k\le K_u(\log n)^{2d/(2+d)}n^{2\beta'/(2\beta'+d)}\qquad\text{and}\qquad k\ge4C_{\delta,n}^4,
$$

where $K_l$ is sufficiently large and $K_u>0$ sufficiently small, depending on $\delta$ and on the constants above. The second condition gives $C_{\delta,n}^2/\sqrt k\le\frac12$. Put

$$
\varepsilon=\Big(\frac{k}{n\,v_d\,(\lambda-\lambda C_{\delta,n}^2/\sqrt k)}\Big)^{1/d},\qquad\bar r_k=2\Big(\frac{4\lambda}{\check C_\beta}\Big)^{1/\beta}C_{\delta,n}^{2/\beta}k^{-1/(2\beta)},
$$

and let $d_{\mathrm{Haus}}$ be the Hausdorff distance.

**Theorem (Jiang).**

1. (estimation; Theorem 1) With probability at least $1-\delta$, for each $C\in\mathcal C_\lambda$ there is a cluster $\hat C$ of DBSCAN$(k,\varepsilon)$ with $d_{\mathrm{Haus}}(C,\hat C)\le\bar r_k$. This is a matched-component statement: other returned clusters, possibly false ones, are not controlled.
2. (false-cluster removal; Algorithm 1 and Theorem 2) Let $\tilde\varepsilon=\big(k/(n\,v_d(\lambda-\lambda C_{\delta,n}^2/k^{1/3}))\big)^{1/d}$, with the cube root in place of the square root, and assume in addition $k\ge\big(\frac{2\lambda}{\lambda-\lambda_0}\big)^3C_{\delta,n}^6$, that is, $\lambda C_{\delta,n}^2/k^{1/3}\le\frac{\lambda-\lambda_0}2$. In particular $k\ge8C_{\delta,n}^6$ and $C_{\delta,n}^2/k^{1/3}\le\frac12$, so $\tilde\varepsilon$ is defined, and the density cutoff $\lambda-\lambda C_{\delta,n}^2/k^{1/3}$ of the second pass is at least $\frac{\lambda+\lambda_0}2$, above the density in the valleys. The source has no such condition, but with $k\ge8C_{\delta,n}^6$ alone the cutoff can be as low as $\frac\lambda2$, below the density of a valley, and then the second pass can join different components. Since $\tilde\varepsilon\ge\varepsilon$, the core points of a cluster of DBSCAN$(k,\varepsilon)$ are core points of one and the same cluster of DBSCAN$(k,\tilde\varepsilon)$. Merge the clusters of the first pass whose core points lie in the same cluster of the second pass; border points go with their clusters. Let $\gamma=\lambda-\sup\{f(x):x\in M\setminus\bigcup_{C\in\mathcal C_\lambda}X_C\}$, which is positive, and $\gamma=\lambda$ if this set is empty. With $K_l,K_u$ depending also on $\gamma$ and on the difference between $\lambda$ and the supremum of $f$ over the points of $M$ at distance at least $r_c$ from every $C\in\mathcal C_\lambda$, which is positive by compactness, with probability at least $1-\delta$ every merged cluster $\hat C$ has some $C\in\mathcal C_\lambda$ with $d_{\mathrm{Haus}}(C,\hat C)\le\bar r_k$.

For fixed parameters the additional condition in part 2 is a lower bound of order $(\log n)^3$ on $k$. It is compatible with the polynomial upper bound on $k$ for all large $n$, but not with the lower end $K_l(\log n)^2$ of the range.

With $k\approx n^{2\beta'/(2\beta'+d)}$ the bound $\bar r_k$ is of order $n^{-1/(2\beta+d\max\{1,\beta\})}$ up to logarithmic factors. This matches the known lower bound for $0<\beta\le1$; for $\beta>1$ the source leaves open whether the rate on a manifold is optimal. If $f$ is a continuous bounded density on $\mathbb R^D$ itself with the same separation conditions, the volume of a ball isn't distorted. The same results then hold with $D$ in place of $d$ and with $\beta$ in place of $\beta'=\min\{1,\beta\}$ in the range of $k$ (Section 8 of the source). The power of $\log n$ in the upper bound then has to depend on $\beta$ too: take $k\le K_u(\log n)^{2D/(2\beta+D)}n^{2\beta/(2\beta+D)}$ with a sufficiently small $K_u$, and keep the lower bounds. This makes $\varepsilon^\beta$ and $\tilde\varepsilon^\beta$ at most a small constant times $C_{\delta,n}^2/\sqrt k$. For $\beta>1$ the factor $(\log n)^{2D/(2+D)}$ would be too large. For example, let $f$ be the standard normal density on $\mathbb R^2$, $\lambda=f(0)$, so that $\beta=2$, and $k=\lfloor c\,n^{2/3}\log n\rfloor$ with a small constant $c>0$. With $t=k/n$ every ball of radius $\varepsilon$ then has mass at most $t-\frac{t^2}2+o(t^2)$, and the probability that there is a core point tends to $0$. With $k$ equal to a small constant times $n^{2\beta/(2\beta+D)}$ the rate is of order $n^{-1/(2\beta+D)}$ up to logarithms for every $\beta$. The range with $\beta'$ would only give the exponent $1/(\beta(2+D))$ for $\beta>1$. For part 2 assume in this case also that the support of $f$ is compact, or directly that $\gamma$ and the other difference in part 2 are positive: ever narrower bumps at infinity can approach the level $\lambda$ from below. The parameter $k$ can be tuned adaptively by estimating $d$ and $\beta$ from the data.

## Expansion

Let $r_k(x)$ be the least radius of a closed ball around $x$ that contains at least $k$ samples, and $f_k(x)=k/(n\,v_d\,r_k(x)^d)$ the $k$-nearest-neighbor estimate of the density. The core points of DBSCAN$(k,\varepsilon)$ are the samples with $f_k(x)\ge\lambda-\lambda C_{\delta,n}^2/\sqrt k$. Prove the following steps.

- **Uniform ball bounds.** Let $F_n$ be the empirical distribution. With probability at least $1-\delta$, for all balls $B$ around the samples and around the points of a fixed finite set that is $1/n$-dense in $M$: $F(B)\ge C_{\delta,n}\sqrt{d\log n}/n$ implies $F_n(B)>0$; $F(B)\ge k/n+C_{\delta,n}\sqrt k/n$ implies $F_n(B)\ge k/n$; and $F(B)\le k/n-C_{\delta,n}\sqrt k/n$ implies $F_n(B)<k/n$ (Lemma 3). This is a relative bound for a class of finite Vapnik–Chervonenkis dimension: it controls balls of mass about $k/n$ up to order $\sqrt k/n$. The linked Vapnik–Chervonenkis inequality is an absolute bound on a countable domain, with an error of order $\sqrt{\log n/n}$, which is larger than $\sqrt k/n$ for every $k\le n$, so the relative form needs its own proof. The same three implications hold for all Euclidean balls, without a restriction on the centers, if $C_{\delta,n}$ is replaced by $A\log(2/\delta)\sqrt{(D+1)\log n}$ and $\sqrt{d\log n}$ by $\sqrt{(D+1)\log n}$, with a sufficiently large absolute constant $A$ and with $K_l$ depending also on $D$, by the relative bound for the balls of $\mathbb R^D$, a class of Vapnik–Chervonenkis dimension $D+1$. On $M$ the steps below need only the balls named first, and hold on the event that their bounds are true. For a density on $\mathbb R^D$ itself use the version for all balls, because no finite set is $1/n$-dense in $\mathbb R^D$.
- **Density bounds.** The volume of $B(x,r)\cap M$ is $v_dr^d$ up to a factor that tends to $1$ as $r/\tau\to0$. Deduce bounds for $f_k(x)$ from above and below by the values of $f$ near $x$, with a relative error of order $C_{\delta,n}/\sqrt k$ (Lemmas 4–6).
- **Separation.** Some cluster is contained in $X_C$, and even in $C^{\oplus r_c}$: there are no core points near $S_C$, nor in $C^{\oplus r_c}$ away from $C$, and the graph has no edge across the valley or across this shell around $C$, because the edges are shorter than their widths (Lemma 7).
- **Connectedness.** This cluster contains all samples within $r_n(C)=\sup_{c\in C}\min_i\|c-X_i\|$ of $C$: they are core points and are joined by chains of core points (Lemma 8).
- **Both directions of the Hausdorff bound.** By the lower bound for $\lambda-f$ and the density bounds, a sample in $C^{\oplus r_c}$ at distance more than $\bar r_k/2$ from $C$ is not a core point. So the core points of the cluster lie within $\bar r_k/2$ of $C$, and since $\varepsilon\le\bar r_k/2$, its border points lie within $\bar r_k$. Conversely, every point of $C$ has a sample within $r_n(C)\le\bar r_k$, and this sample belongs to the cluster (proof of Theorem 1).
- **Core points of the first pass.** By compactness $f$ stays below $\lambda$ by a fixed amount outside $\bigcup_{C\in\mathcal C_\lambda}C^{\oplus r_c}$, in particular outside $\bigcup_{C\in\mathcal C_\lambda}X_C$, where the difference is at least $\gamma$. So for suitable $K_l,K_u$ every core point of the first pass lies in some $C^{\oplus r_c}$, and by the regularity at the boundary its distance from $C$ is at most $\bar r_k/2$, which is of order $(C_{\delta,n}^2/\sqrt k)^{1/\beta}$. False clusters arise from fluctuations of the density estimate at such points near the level.
- **Merging.** The second pass, whose density correction uses $k^{1/3}$ instead of $\sqrt k$, does two things.

    It does not join different components. Its cutoff is at least $\frac{\lambda+\lambda_0}2$, and $f<\lambda_0$ within distance $r_s$ of $S_C$. Balls of radius $\tilde\varepsilon$ around points close to $S_C$ stay in this valley, so their counts exclude core points there. Two samples at distance at most $\tilde\varepsilon$ are joined by a path in $M$ of length at most $2\tilde\varepsilon$, because the reach of $M$ is positive. If this path meets $S_C$, both samples are close to $S_C$ and are no core points. So no edge leads out of $X_C$.

    It joins all core points of the first pass near the same $C$. Follow a shortest path in $M$ from such a point to $C$. By the regularity at the boundary, and since $\tilde\varepsilon^\beta$ is at most of order $C_{\delta,n}^2/\sqrt k$ by the upper bound on $k$, the density on the balls of radius $\tilde\varepsilon$ around the points of the path is at least $\lambda$ minus a term of order $C_{\delta,n}^2/\sqrt k$. For large $K_l$ this is less than the correction $\lambda C_{\delta,n}^2/k^{1/3}$ of the second pass. So the uniform ball bounds give a chain of core points of the second pass from the given point to the samples near $C$, which lie in one cluster by the step on connectedness.

    So every false cluster is merged with the cluster that matches the same $C$, inside the same isolated region, and different components stay apart. The border points of the first pass are added to the merged clusters at the end; the assignment of border points in the second pass is not used. The source gives this step as a sketch; the constants $K_l,K_u$ have to be adapted to $\tilde\varepsilon$ and to the two differences in part 2.

## Depends on

None.

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md): an absolute bound on countable domains; the relative bound for balls is a step of the Expansion

## Sources

- H. Jiang, *Density level set estimation on manifolds with DBSCAN*, Proceedings of the 34th International Conference on Machine Learning, PMLR 70 (2017), Assumptions 1–3, Lemmas 2–8, Section 5.2 (parameter settings), Theorems 1–2 and Sections 6–8. [https://proceedings.mlr.press/v70/jiang17a.html](https://proceedings.mlr.press/v70/jiang17a.html). Theorem 2, Section 8 and Appendix E (proof sketch of Theorem 2) were read in arXiv:1703.03503.
