# Covariance decomposition over graph paths

This page asks how the covariance of two variables splits into contributions from the paths that join them. The paths are taken in the undirected graph implied by the concentration matrix of a random vector, and each path gets a weight.

**Setting.** Let $X_V$ be a random vector (e.g. expression levels of genes $V$) with positive definite covariance $\Sigma=(\sigma_{uv})$ and concentration matrix $K=\Sigma^{-1}=(\kappa_{uv})$, and let $\mathcal G=(V,E)$ be the undirected graph implied by $K$: $\{u,v\}\in E$ iff $\kappa_{uv}\neq0$. For distinct $x,y\in V$, a path from $x$ to $y$ in $\mathcal G$ is a sequence $\pi=\langle x=v_1,\dots,v_k=y\rangle$ of $k\ge2$ distinct vertices with $\{v_i,v_{i+1}\}\in E$ for $i=1,\dots,k-1$. Its vertex set is $P=V(\pi)$, $|P|$ is the number of vertices in $P$, and $E(\pi)$ is its set of edges. For a path $\pi$ in $\mathcal G$ with vertex set $P$ define the **path weight**

$$
w(\pi,\Sigma)=(-1)^{|P|+1}\,|\Sigma_{PP}|\prod_{\{u,v\}\in E(\pi)}\kappa_{uv}=(-1)^{|P|+1}\,\frac{|K_{\bar P\bar P}|}{|K|}\prod_{\{u,v\}\in E(\pi)}\kappa_{uv},
$$

with $\bar P=V\setminus P$, $|\cdot|$ the determinant, $\Sigma_{PP}$ and $K_{\bar P\bar P}$ the submatrices indexed by $P$ and $\bar P$, and $|K_{\emptyset\emptyset}|=1$.

**Theorem (covariance decomposition over paths, Jones and West; Theorem 2.1).** For all distinct $x,y\in V$ (that is, $x\neq y$), $\sigma_{xy}=\sum_{\pi\in\Pi_{xy}}w(\pi,\Sigma)$, where $\Pi_{xy}$ is the set of all paths from $x$ to $y$ in $\mathcal G$.

## Sources

- A. Roverato and R. Castelo, "The networked partial correlation and its application to the analysis of genetic interactions", arXiv:1510.02510 (2015), Theorem 2.1 (Section 2), <https://doi.org/10.48550/arXiv.1510.02510>.
