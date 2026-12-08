# Networked partial covariance and correlation

This page names the weight of a single edge $\{x,y\}$ in the covariance decomposition over paths. It also gives the normalized form of that weight, so that the edges of one network can be compared on a common scale.

**Setting.** Let $X_V$ be a random vector (e.g. expression levels of genes $V$) with positive definite covariance $\Sigma$ and concentration matrix $K=\Sigma^{-1}=(\kappa_{uv})$, and let $\mathcal G=(V,E)$ be the undirected graph implied by $K$: $\{u,v\}\in E$ iff $\kappa_{uv}\neq0$. For $x,y\in V$ let $R=V\setminus\{x,y\}$. For disjoint $A,B\subseteq V$, $\Sigma_{AA\mid B}=\Sigma_{AA}-\Sigma_{AB}\Sigma_{BB}^{-1}\Sigma_{BA}$ is the partial covariance matrix of $X_A$ given $X_B$. The partial covariance $\sigma_{xy\mid R}$ and the partial variances $\sigma_{xx\mid R},\sigma_{yy\mid R}$ are the entries of $\Sigma_{\{x,y\}\{x,y\}\mid R}$. The **vector alienation coefficient** of disjoint $A,B\subseteq V$ is $\lambda_{A.B}=|\Sigma_{A\cup B,A\cup B}|/(|\Sigma_{AA}||\Sigma_{BB}|)$, with $|\cdot|$ the determinant. The **vector correlation** is $\rho_{A.B}=\sqrt{1-\lambda_{A.B}}$. For an edge $\{x,y\}\in E$, the ratio $\sigma_{xy\mid R}/(1-\rho^2_{\{x,y\}.R})$ is the weight of the single-edge path $\langle x,y\rangle$ in the covariance decomposition over paths.

**Definition.** For $x,y\in V$ with $R=V\setminus\{x,y\}$, let $\omega_{xy\mid R}=\sigma_{xy\mid R}/(1-\rho^2_{\{x,y\}.R})$. This quantity $\omega_{xy\mid R}$ is the **networked partial covariance**; normalizing gives the **networked partial correlation**

$$
\psi_{xy\mid R}=\frac{\omega_{xy\mid R}}{\sqrt{\sigma_{xx\mid R}\,\sigma_{yy\mid R}}}=\frac{\rho_{xy\mid R}}{1-\rho^2_{\{x,y\}.R}},\qquad \rho_{xy\mid R}=\frac{-\kappa_{xy}}{\sqrt{\kappa_{xx}\kappa_{yy}}} ,
$$

where $\rho_{xy\mid R}$ is the partial correlation of $X_x,X_y$ given $X_R$. The networked partial correlation may exceed $1$ in absolute value.

## Expansion

In the yeast application, networked partial correlations of coexpressed gene pairs are estimated by limited-order versions of the decomposition. They separate genetically interacting pairs better than marginal or ordinary partial correlations.

## Sources

- A. Roverato and R. Castelo, "The networked partial correlation and its application to the analysis of genetic interactions", arXiv:1510.02510 (2015), Section 3 (networked partial covariance and networked partial correlation), <https://doi.org/10.48550/arXiv.1510.02510>.
