# Variational Principle for Conformation Dynamics

For a reversible stationary Markov process, the sum of the leading eigenvalues of the transfer operator is the maximum of the summed autocorrelations over orthonormal functions, so finite-basis Ritz estimates of eigenvalues and implied timescales are lower bounds, with Markov state models as the indicator-basis case.

Let $\mu$ be a probability measure on a measurable space $E$ and $(X_t)_{t\ge0}$ a stationary Markov process with law $\mu$ at each time, reversible, with generator $\mathcal L$ self-adjoint and nonpositive on $L^2(\mu)$. For a lag $\tau>0$ let $T_\tau=e^{\tau\mathcal L}$, so $\langle f,T_\tau g\rangle_\mu=\mathbb E[f(X_0)g(X_\tau)]$ and $T_\tau$ is self-adjoint with spectrum in $[0,1]$ and $T_\tau1=1$. Assume the top of the spectrum consists of eigenvalues $1=\lambda_1>\lambda_2\ge\dots\ge\lambda_m$ of finite multiplicity, counted with multiplicity, all strictly above the rest of the spectrum, with $\mu$-orthonormal eigenfunctions $\psi_1=1,\psi_2,\dots,\psi_m$.

(i) For $1\le k\le m$,

$$
\sum_{i=1}^k\lambda_i=\max\Big\lbrace\sum_{i=1}^k\langle f_i,T_\tau f_i\rangle_\mu:\ f_1,\dots,f_k\in L^2(\mu),\ \langle f_i,f_l\rangle_\mu=\delta_{il}\Big\rbrace,
$$

and the maximum is attained at $f_i=\psi_i$.

(ii) Let $\chi_1,\dots,\chi_n\in L^2(\mu)$ be linearly independent, with $C(0)_{il}=\langle\chi_i,\chi_l\rangle_\mu$ and $C(\tau)_{il}=\langle\chi_i,T_\tau\chi_l\rangle_\mu$, and let $\hat\lambda_1\ge\dots\ge\hat\lambda_n$ be the eigenvalues of the generalized eigenproblem $C(\tau)u=\hat\lambda C(0)u$. Then $\hat\lambda_i\le\lambda_i$ for all $i\le\min(n,m)$, and if $0<\hat\lambda_i\le\lambda_i<1$ the implied timescales satisfy $-\tau/\log\hat\lambda_i\le-\tau/\log\lambda_i$.

(iii) If $\chi_i=\mathbf 1_{S_i}$ for a partition of $E$ into measurable sets with $\mu(S_i)>0$, then $C(0)=\mathrm{diag}(\mu(S_i))$ and the $\hat\lambda_i$ are the eigenvalues of the Markov state model transition matrix $P_{il}=\mathbb P_\mu(X_\tau\in S_l\mid X_0\in S_i)$, with $\hat\lambda_1=1$.

## Context

The variational principle turns the estimation of slow molecular kinetics into an optimization problem with a guaranteed one-sided error, so that better basis sets can be compared objectively. It underlies Markov state model construction, time-lagged component analysis and neural-network estimators of slow modes.

## Depends on

None.

## Proof depends on

None.

## Expansion

Spectral properties follow from $T_\tau=e^{\tau\mathcal L}$ with $\mathcal L\le0$ self-adjoint, giving spectrum in $[0,1]$, and $\mathcal L1=0$. Part (i) is Ky Fan's maximum principle for self-adjoint operators whose top spectrum is discrete and isolated, proved by expanding the trial family in the eigenbasis and using the min-max characterization. Part (ii) is the Rayleigh-Ritz method: in $\mu$-orthonormal coordinates of $V=\mathrm{span}(\chi_i)$ the generalized eigenvalues are the eigenvalues of the compression of $T_\tau$ to $V$, and the Courant-Fischer theorem gives $\hat\lambda_i\le\lambda_i$; monotonicity of $s\mapsto-\tau/\log s$ on $(0,1)$ gives the timescale bound. Part (iii) is the computation $C(\tau)_{il}=\mu(S_i)P_{il}$, so the generalized eigenproblem is equivalent to $Pu=\hat\lambda u$, and the constant function lies in $V$. Prerequisites: spectral theorem and functional calculus for unbounded self-adjoint operators, the Courant-Fischer and Ky Fan principles in Hilbert space, and stationarity identities for Markov semigroups.

## Sources

- F. Noe, F. Nuske, A variational approach to modeling slow processes in stochastic dynamical systems, Multiscale Model. Simul. 11 (2013) 635-655. [doi:10.1137/110858616](https://doi.org/10.1137/110858616)
- F. Nuske, B. G. Keller, G. Perez-Hernandez, A. S. J. S. Mey, F. Noe, Variational approach to molecular kinetics, J. Chem. Theory Comput. 10 (2014) 1739-1752. [doi:10.1021/ct4009156](https://doi.org/10.1021/ct4009156)
