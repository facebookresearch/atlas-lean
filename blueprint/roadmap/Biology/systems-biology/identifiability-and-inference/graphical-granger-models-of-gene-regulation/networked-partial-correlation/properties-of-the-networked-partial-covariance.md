# Properties of the networked partial covariance

This page compares the networked partial covariance of a pair of variables with their ordinary partial covariance. It asks how the networked partial covariance behaves when the pair is not joined by an edge, and when the pair is not linked to the rest of the network.

**Setting.** Let $X_V$ be a random vector (e.g. expression levels of genes $V$) with positive definite covariance $\Sigma$ and concentration matrix $K=\Sigma^{-1}=(\kappa_{uv})$, and let $\mathcal G=(V,E)$ be the undirected graph implied by $K$: $\{u,v\}\in E$ iff $\kappa_{uv}\neq0$. Thus the edge $\{x,y\}$ is absent exactly when $\kappa_{xy}=0$. For $x,y\in V$ let $R=V\setminus\{x,y\}$. The partial covariance $\sigma_{xy\mid R}$ of $X_x,X_y$ given $X_R$ is the $(x,y)$ entry of $\Sigma_{PP}-\Sigma_{PR}\Sigma_{RR}^{-1}\Sigma_{RP}$ with $P=\{x,y\}$, where $\Sigma_{AB}$ is the submatrix of $\Sigma$ with rows $A$ and columns $B$. The **vector alienation coefficient** of disjoint $A,B\subseteq V$ is $\lambda_{A.B}=|\Sigma_{A\cup B,A\cup B}|/(|\Sigma_{AA}||\Sigma_{BB}|)$, with $|\cdot|$ the determinant. The **vector correlation** is $\rho_{A.B}=\sqrt{1-\lambda_{A.B}}$, which lies in $[0,1)$. The pair $\{x,y\}$ is uncorrelated with the rest of the network when $\rho_{\{x,y\}.R}=0$. The **networked partial covariance** is $\omega_{xy\mid R}=\sigma_{xy\mid R}/(1-\rho^2_{\{x,y\}.R})$. For an edge, it is the weight of the single-edge path $\langle x,y\rangle$ in the covariance decomposition over paths.

**Lemma.** For $x,y\in V$ with $R=V\setminus\{x,y\}$, $\omega_{xy\mid R}$ vanishes exactly when the edge is absent, has the sign of the partial covariance, satisfies $|\omega_{xy\mid R}|\ge|\sigma_{xy\mid R}|$, and equals $\sigma_{xy\mid R}$ when the pair $\{x,y\}$ is uncorrelated with the rest of the network.

## Sources

- A. Roverato and R. Castelo, "The networked partial correlation and its application to the analysis of genetic interactions", arXiv:1510.02510 (2015), Section 3 (properties following Theorem 3.1), <https://doi.org/10.48550/arXiv.1510.02510>.
