# Resistance of an equilibrium

The resistance is a resilience measure of a stable equilibrium of a planar system. It quantifies the depth of the equilibrium's basin of attraction, that is, how strongly the flow inside the basin absorbs perturbations, relative to a bounded region of interest.

Let $X'=F(X)$, $X\in\mathbb R^2$, with $F\in C^1$, have an asymptotically stable equilibrium $P$ with basin of attraction $\mathcal A(P)$, the set of initial states whose trajectories converge to $P$. Fix a bounded region of interest $C$ of positive area containing the relevant attractors. $J(X)=F'(X)$ is the Jacobian matrix of $F$ at $X$, $I$ is the $2\times2$ identity matrix, and $dt$ is an infinitesimal time. The singular values $\sigma_i(X)$, $i=1,2$, of a matrix $\mathcal J$ are the square roots of the eigenvalues of $\mathcal J^\top\mathcal J$. $dX$ is the area element of the plane.

**Definition.** With the instantaneous Jacobian $\mathcal J_{dt}(X)=I+J(X)\,dt$, local Lyapunov exponents $\lambda_i(X)=\frac{1}{dt}\ln\sigma_i(X)$ from the singular values $\sigma_i(X)$ of $\mathcal J_{dt}(X)$, and local resistance $R(X)=-\max_i\lambda_i(X)$, the **resistance** (depth of the basin) of $P$ is $Res(P)=\frac{\iint_{\mathcal A(P)\cap C}R(X)\,dX}{\iint_CR(X)\,dX}$.

## Expansion

Resistance measures how strongly the flow pulls perturbed states back, i.e. how many small perturbations are absorbed before a transition. In a bistable tumour–normal tissue model this matters for therapy: a more resistant cancer equilibrium needs more or larger treatment doses to be pushed into the basin of the cure equilibrium. For $\sigma_i$: as $dt\to0$, $\lambda_i(X)$ tends to the eigenvalues of the symmetric part $\frac12(J+J^\top)$, so $R(X)$ is minus the largest instantaneous stretching rate.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. C. Fassoni and H. M. Yang, *An ecological resilience perspective on cancer: insights from a toy model*, arXiv:1604.08921 (2016), Section 5.3. <https://doi.org/10.48550/arXiv.1604.08921>
