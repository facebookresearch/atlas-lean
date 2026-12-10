# Relaxation to quasi-stationarity at the gap rate

This page concerns a density-dependent birth–death process killed at $0$, for a fixed scaling parameter $K$. It asks how fast its killed semigroup, renormalized by the extinction rate, approaches its quasi-stationary limit in the weighted space $\ell^2(\pi^{(K)})$.

**Setting.** Fix $K\in\mathbb{Z}_{>0}$. Let $X^{(K)}$ be the density-dependent birth–death process on $\{0,1,2,\dots\}$ with rates $Kb(n/K)$, $Kd(n/K)$. So its birth rate is $\lambda^{(K)}_n=Kb(n/K)$ and its death rate is $\mu^{(K)}_n=Kd(n/K)$ in state $n\ge1$, where $b(0)=d(0)=0$. The process is killed at $0$, under the assumptions of the large-population spectral limit: $0$ repelling ($b'(0)>d'(0)>0$), a unique attracting positive equilibrium $x_*$ ($b(x_*)=d(x_*)$, $b'(x_*)<d'(x_*)$). Let $T_0$ be the extinction time, the first time $t>0$ with $X^{(K)}_t=0$. Let $\pi^{(K)}_1=1/\mu^{(K)}_1$ and $\pi^{(K)}_n=\lambda^{(K)}_1\cdots\lambda^{(K)}_{n-1}/(\mu^{(K)}_1\cdots\mu^{(K)}_n)$ for $n\ge2$. Let $\ell^2(\pi^{(K)})$ be the Hilbert space of sequences $(v_n)_{n\ge1}$ with $\sum_{n\ge1}|v_n|^2\pi^{(K)}_n<\infty$, with scalar product $\langle v,w\rangle_{\pi^{(K)}}=\sum_{n\ge1}\bar v_nw_n\pi^{(K)}_n$ and norm $\|\cdot\|_{\ell^2(\pi^{(K)})}$, and let $\mathbf 1=(1,1,\dots)$. The generator of the killed process, $L_Kf(n)=\lambda^{(K)}_n\big(f(n+1)-f(n)\big)+\mu^{(K)}_n\big(f(n-1)\mathbf 1_{\{n>1\}}-f(n)\big)$, is self-adjoint in $\ell^2(\pi^{(K)})$ and has a discrete spectrum of simple negative eigenvalues. Write $-\rho^{(K)}_0>-\rho^{(K)}_1$ for the two leading eigenvalues of the killed generator in $\ell^2(\pi^{(K)})$, and $\psi^{(K)}_0$ for the leading normalized (real) eigenvector. The quasi-stationary distribution is $\nu^{(K)}(\{n\})=\pi^{(K)}_n\psi^{(K)}_0(n)/\langle\psi^{(K)}_0,\mathbf 1\rangle_{\pi^{(K)}}$, and $\nu^{(K)}(\psi)=\sum_{n\ge1}\psi(n)\,\nu^{(K)}(\{n\})$. The killed semigroup is $S^{(K)}_tf(n)=\mathbb{E}_n[f(X^{(K)}_t)\mathbf{1}_{\{T_0>t\}}]$.

**Proposition.** Fix $K$. For $\psi\in\ell^2(\pi^{(K)})$ and $t>0$,

$$\Big\|e^{\rho^{(K)}_0t}S^{(K)}_t\psi-\psi^{(K)}_0\,\langle\psi^{(K)}_0,\mathbf{1}\rangle_{\pi^{(K)}}\,\nu^{(K)}(\psi)\Big\|_{\ell^2(\pi^{(K)})}\le\|\psi\|_{\ell^2(\pi^{(K)})}\,e^{-(\rho^{(K)}_1-\rho^{(K)}_0)t}.$$

## Depends on

None.

## Proof depends on

None.

## Expansion

The bound itself is the spectral theorem for the self-adjoint killed generator, after projecting off the leading eigenvector.

## Sources

- J. -r. Chazottes, P. Collet and S. Méléard, "Large population limit of the spectrum of killed birth-and-death processes", Journal of Functional Analysis 285 (2023), 110092, <https://doi.org/10.1016/j.jfa.2023.110092>; numbering as in arXiv:2204.10748: Section 1.5, the inequality recalled before Proposition 1.4.
