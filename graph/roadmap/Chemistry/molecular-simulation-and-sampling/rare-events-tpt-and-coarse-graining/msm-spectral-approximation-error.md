# Approximation Error Bound for Markov State Models

The propagation error of a Markov state model built on a partition is bounded by the projection error $\delta$ of the dominant eigenfunctions onto step functions plus a spectral term that decays with lag time, and in the one-mode case the relative error of the leading nontrivial eigenvalue lies between $\delta^2(1-\eta)$ and $\delta^2$.

Let $\mu$ be a probability measure and $T=T_\tau$ a self-adjoint transfer operator on $L^2(\mu)$ with $T1=1$ and $\lVert T\rVert\le1$. Assume eigenvalues $1=\lambda_0>\lambda_1\ge\dots\ge\lambda_m$ with $\mu$-orthonormal eigenfunctions $u_0=1,u_1,\dots,u_m$, and, with $\Pi$ the orthogonal projection onto $\mathrm{span}(u_0,\dots,u_m)$ and $\Pi^\perp=I-\Pi$, that $\lVert T\Pi^\perp\rVert\le r<\lambda_m$. Put $\eta=r/\lambda_1<1$. Let $A_1,\dots,A_n$ ($n\ge2$) be a measurable partition with $\mu(A_i)>0$, $Q$ the orthogonal projection onto $D_n=\mathrm{span}(\mathbf 1_{A_1},\dots,\mathbf 1_{A_n})$, $Q^\perp=I-Q$, $P=QTQ$ the Markov state model transfer operator (its matrix in the basis $\mathbf 1_{A_i}/\mu(A_i)$ is the MSM transition matrix), $\delta_j=\lVert Q^\perp u_j\rVert$ and $\delta=\max_{1\le j\le m}\delta_j$.

(i) For every $k\in\mathbb N$, the error $E(k)=\lVert QT^kQ-P^k\rVert$ satisfies

$$
E(k)\le\min\big\lbrace2,C(\delta,\eta,k)\big\rbrace\lambda_1^k,\qquad C(\delta,\eta,k)=(m\delta+\eta)m^{1/2}(k-1)\delta+\frac{\eta(1-\eta^{k-1})}{1-\eta}.
$$

(ii) Suppose $m=1$, $T$ is positive semidefinite (as for $T_\tau=e^{\tau\mathcal L}$ with $\mathcal L$ self-adjoint and nonpositive), $\delta_1<1$, and the supremum of the spectrum of $T$ on the orthogonal complement of $\mathrm{span}(1,u_1)$ is at most $r$. Let $\hat\lambda_1$ be the second largest eigenvalue of $P$ on $D_n$. Then

$$
\delta_1^2(1-\eta)\lambda_1\le\lambda_1-\hat\lambda_1\le\delta_1^2\lambda_1 .
$$

If moreover $T=T_\tau=e^{\tau\mathcal L}$ and $\lambda_1<1$, the implied timescales $t_1=-\tau/\log\lambda_1$ and $\hat t_1=-\tau/\log\hat\lambda_1$ satisfy $0\le1/\hat t_1-1/t_1\le-\log(1-\delta_1^2)/\tau$, so the timescale error vanishes as $\tau\to\infty$ at fixed partition.

## Context

Markov state models compress long molecular dynamics into a small transition matrix between conformational states, and this theorem tells practitioners how the choice of partition and lag time controls their accuracy. Partitions that resolve the dominant eigenfunctions well, especially in transition regions, and longer lag times both reduce the error.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i) one decomposes $T^k=(T\Pi)^k+(T\Pi^\perp)^k$, valid because $\Pi$ commutes with the self-adjoint $T$, and compares $QT^kQ$ with $(QTQ)^k$ term by term; the dominant part contributes the projection-error terms through $\lVert Q^\perp u_j\rVert$, and the remainder contributes geometric sums in $r$, giving $C$ after normalization by $\lambda_1^k$, while the bound $2\lambda_1^k$ comes from comparing both operators with the projection onto constants. For (ii), write $f\in D_n$ with $f\perp1$ and $\lVert f\rVert=1$ as $f=au_1+g$ with $g\perp\mathrm{span}(1,u_1)$ and $a=\langle f,Qu_1\rangle$, so $a^2\le1-\delta_1^2$ and $\langle f,Tf\rangle\le\lambda_1a^2+r(1-a^2)\le\lambda_1(1-\delta_1^2)+r\delta_1^2$, which bounds $\hat\lambda_1$ from above. For the lower bound, test $Qu_1=u_1-w$ with $w=Q^\perp u_1$: using $\langle w,u_1\rangle=\delta_1^2$ and $T\ge0$ on the part of $w$ orthogonal to $u_1$ one gets $\langle Qu_1,TQu_1\rangle\ge\lambda_1(1-\delta_1^2)^2$, hence $\hat\lambda_1\ge\lambda_1(1-\delta_1^2)$, and the timescale bound follows by taking logarithms. Prerequisites: spectral decomposition of self-adjoint operators with isolated top spectrum, orthogonal projections onto step-function spaces, and Rayleigh quotient characterizations of compressed operators.

## Sources

- M. Sarich, F. Noe, C. Schutte, On the approximation quality of Markov state models, Multiscale Model. Simul. 8 (2010) 1154-1177. [doi:10.1137/090764049](https://doi.org/10.1137/090764049)
