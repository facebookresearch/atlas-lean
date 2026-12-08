# Single-edge path weight from partial covariance

This page concerns the path weight of a path made of one edge $\{x,y\}$ of the graph implied by a concentration matrix. It asks what this weight measures in terms of the pair $\{x,y\}$ and its link to the other variables of the network.

**Setting.** Let $X_V$ be a random vector (e.g. expression levels of genes $V$) with positive definite covariance $\Sigma$ and concentration matrix $K=\Sigma^{-1}=(\kappa_{uv})$, and let $\mathcal G=(V,E)$ be the undirected graph implied by $K$: $\{u,v\}\in E$ iff $\kappa_{uv}\neq0$. For a path $\pi$ in $\mathcal G$ (a sequence of distinct vertices in which consecutive vertices are joined by an edge) with vertex set $P$, number of vertices $|P|$ and edge set $E(\pi)$, the **path weight** is

$$
w(\pi,\Sigma)=(-1)^{|P|+1}\,|\Sigma_{PP}|\prod_{\{u,v\}\in E(\pi)}\kappa_{uv},
$$

where $|\cdot|$ is the determinant and $\Sigma_{PP}$ is the submatrix of $\Sigma$ indexed by $P$. For an edge $\{x,y\}\in E$, $\langle x,y\rangle$ is the single-edge path from $x$ to $y$. For disjoint $A,B\subseteq V$, $\Sigma_{AA\mid B}=\Sigma_{AA}-\Sigma_{AB}\Sigma_{BB}^{-1}\Sigma_{BA}$ is the partial covariance matrix of $X_A$ given $X_B$. Here $\Sigma_{AB}$ is the submatrix of $\Sigma$ with rows $A$ and columns $B$. The partial covariance $\sigma_{xy\mid R}$ of $X_x,X_y$ given $X_R$ is the $(x,y)$ entry of $\Sigma_{\{x,y\}\{x,y\}\mid R}$. For disjoint $A,B\subseteq V$ the **vector alienation coefficient** is $\lambda_{A.B}=|\Sigma_{A\cup B,A\cup B}|/(|\Sigma_{AA}||\Sigma_{BB}|)=\prod_i(1-\varrho_i^2)$ over the canonical correlations $\varrho_i$, $i=1,\dots,\min(|A|,|B|)$, between $X_A$ and $X_B$. The **vector correlation** is $\rho_{A.B}=\sqrt{1-\lambda_{A.B}}$.

**Theorem (Theorem 3.1).** For every edge $\{x,y\}\in E$, with $R=V\setminus\{x,y\}$,

$$
w(\langle x,y\rangle,\Sigma)=\frac{\sigma_{xy\mid R}}{1-\rho^2_{\{x,y\}.R}} ,
$$

where $\sigma_{xy\mid R}$ is the partial covariance of $X_x,X_y$ given $X_R$.

## Expansion

For the single-edge path, $P=\{x,y\}$ and $w=-|\Sigma_{PP}|\kappa_{xy}$. The partial covariance matrix of $X_P$ given $X_R$ is $(K_{PP})^{-1}$, so $\sigma_{xy\mid R}=-\kappa_{xy}/|K_{PP}|$ and $|\Sigma_{PP\mid R}|=1/|K_{PP}|$. Hence $w=\sigma_{xy\mid R}\,|\Sigma_{PP}|/|\Sigma_{PP\mid R}|$. By the Schur complement $|\Sigma|=|\Sigma_{RR}|\,|\Sigma_{PP\mid R}|$, so $|\Sigma_{PP\mid R}|/|\Sigma_{PP}|=|\Sigma|/(|\Sigma_{PP}||\Sigma_{RR}|)=\lambda_{P.R}=1-\rho^2_{P.R}$, which is the claim.

## Sources

- A. Roverato and R. Castelo, "The networked partial correlation and its application to the analysis of genetic interactions", arXiv:1510.02510 (2015), Theorem 3.1 (Section 3), <https://doi.org/10.48550/arXiv.1510.02510>.
