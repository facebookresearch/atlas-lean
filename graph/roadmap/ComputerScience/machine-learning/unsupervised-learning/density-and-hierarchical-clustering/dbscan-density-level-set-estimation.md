# DBSCAN recovers density level sets at minimax rates

DBSCAN with tuned parameters estimates each connected component of a density level set on a manifold in Hausdorff distance at near-minimax rates, and a second DBSCAN pass removes false clusters so that every returned cluster matches a true component.

**Theorem (Jiang).** Let $F$ have density $f$ with respect to the uniform measure on $M$, where $M\subset\mathcal X\subseteq\mathbb R^D$ is a $d$-dimensional smooth compact Riemannian manifold without boundary, of bounded volume and condition number $1/\tau$, and $f$ is continuous and bounded. Fix $\lambda>0$ and let $\mathcal C_\lambda$ be the connected components of $\{x\in M:f(x)\ge\lambda\}$. Assume the separation conditions of the source: there are $\check C_\beta,\hat C_\beta,\beta,r_s,r_c>0$ and $0<\lambda_0<\lambda$ such that each $C\in\mathcal C_\lambda$ lies, with $C^{\oplus r_c}\subseteq A_C$, in a connected component $A_C$ of $\{f\ge\lambda_0\}$ that meets no other component of $\mathcal C_\lambda$ and is $r_s$-separated from the rest of $\{f\ge\lambda_0\}$, and $\check C_\beta d(x,C)^\beta\le\lambda-f(x)\le\hat C_\beta d(x,C)^\beta$ for $x\in C^{\oplus r_c}\setminus C$. For $C\in\mathcal C_\lambda$ let $S_C$ be the set separating $A_C$ from the rest of $\{f\ge\lambda_0\}$ and $X_C=\{x:\text{some path from }x\text{ to a point of }C\text{ avoids }S_C\}$, the region isolated from other components by the valley. Let $C_{\delta,n}=C_0\log(2/\delta)\sqrt{d\log n}$ with the universal constant $C_0$ of the uniform ball-mass bound, and run DBSCAN with $\mathrm{minPts}=k$ and $\varepsilon=\big(k/(n\,v_d(\lambda-\lambda C_{\delta,n}^2/\sqrt k))\big)^{1/d}$, where

$$
K_l(\log n)^2\le k\le K_u(\log n)^{2d/(2+d)}n^{2\beta'/(2\beta'+d)},\qquad\beta'=\min\{1,\beta\},
$$

for suitable constants $K_l,K_u$, and additionally $k\ge4C_{\delta,n}^4$, so that $C_{\delta,n}^2/\sqrt k\le1/2$ and $\varepsilon$ is a well-defined positive radius. Write $\bar r_k=2(4\lambda/\check C_\beta)^{1/\beta}C_{\delta,n}^{2/\beta}k^{-1/(2\beta)}$ and let $d_{\mathrm{Haus}}$ be the Hausdorff distance.

1. (estimation; Theorem 1) With probability at least $1-\delta$, for each $C\in\mathcal C_\lambda$ there is a returned cluster $\hat C$ with $d_{\mathrm{Haus}}(C,\hat C)\le\bar r_k$. This is a matched-component statement: other returned clusters, possibly false ones, are not controlled.
2. (false-cluster removal; Algorithm 1 and Theorem 2) Let $\hat{\mathcal C}_\lambda$ be the clusters of DBSCAN$(k,\varepsilon)$ and $\hat{\mathcal D}_\lambda$ those of DBSCAN$(k,\tilde\varepsilon)$ with $\tilde\varepsilon=\big(k/(n\,v_d(\lambda-\lambda C_{\delta,n}^2/k^{1/3}))\big)^{1/d}$ (the cube root as in the source's Algorithm 1), and return $\tilde{\mathcal C}_\lambda$, obtained by merging the clusters of $\hat{\mathcal C}_\lambda$ that are contained in the same cluster of $\hat{\mathcal D}_\lambda$. Let $\gamma=\lambda-\sup_{x\in M\setminus\cup_{C\in\mathcal C_\lambda}X_C}f(x)$, which is positive. For this part assume in addition $k\ge8C_{\delta,n}^6$, so that $C_{\delta,n}^2/k^{1/3}\le1/2$ and $\tilde\varepsilon$ is a well-defined positive radius; since $C_{\delta,n}$ grows only logarithmically, this is compatible with the polynomial upper cutoff on $k$ for all large $n$ (but not with the lower end $K_l(\log n)^2$ of the range above). With $K_l,K_u$ depending additionally on $\gamma$, with probability at least $1-\delta$, every cluster $\hat C$ $\hat C\in\tilde{\mathcal C}_\lambda$ has some $C\in\mathcal C_\lambda$ with $d_{\mathrm{Haus}}(C,\hat C)\le\bar r_k$.

With $k\approx n^{2\beta'/(2\beta'+d)}$ this gives Hausdorff error of order $n^{-1/(2\beta+d\max\{1,\beta\})}$ up to logarithmic factors, matching the known lower bound for $0<\beta\le1$; in the full-dimensional case the rate is of order $n^{-1/(2\beta+D)}$ up to logarithms, and $k$ can be tuned adaptively by estimating $d$ and $\beta$.

## Expansion

Interpret DBSCAN clusters as connected components of the $\varepsilon$-neighborhood graph on core points, which are the samples whose $k$-NN density estimate is at least $\lambda-\lambda C_{\delta,n}^2/\sqrt k$. Using uniform convergence of empirical masses of Euclidean balls (a VC-class argument: for all balls $B$, $F(B)\ge C_{\delta,n}\sqrt{d\log n}/n$ implies $F_n(B)>0$, and $F(B)\ge k/n+C_{\delta,n}\sqrt k/n$ implies $F_n(B)\ge k/n$, with probability $1-\delta$) and the resulting $k$-NN density bounds, show separation (some returned cluster lies inside the region $X_C$ isolated by the valley) and connectedness (that cluster contains all samples within $r_n(C)$ of $C$). The boundary regularity converts density error into the distance $\bar r_k$, giving both directions of the Hausdorff bound for the matched cluster. False clusters arise from fluctuations in the valleys; the second pass with radius $\tilde\varepsilon$, whose density correction uses $k^{1/3}$ instead of $\sqrt k$, connects every false cluster to the true one inside the same isolated region, and merging along the second-pass clusters removes them.

## Depends on

None.

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../pac-learning/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)

## Sources

- H. Jiang, *Density level set estimation on manifolds with DBSCAN*, Proceedings of the 34th International Conference on Machine Learning, PMLR 70 (2017), Assumptions 1–3, Section 5.2 (parameter settings), Theorems 1–2 and Section 6. [https://proceedings.mlr.press/v70/jiang17a.html](https://proceedings.mlr.press/v70/jiang17a.html)
