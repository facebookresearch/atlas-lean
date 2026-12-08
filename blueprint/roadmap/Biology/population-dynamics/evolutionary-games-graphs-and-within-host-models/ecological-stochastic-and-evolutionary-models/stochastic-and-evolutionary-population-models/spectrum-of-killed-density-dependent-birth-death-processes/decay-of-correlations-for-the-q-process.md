# Decay of correlations for the Q-process

This page concerns, for a fixed scaling parameter $K$, the $Q$-process of a density-dependent birth–death process killed at $0$, that is, the process conditioned never to go extinct. It asks how fast the correlations of this process under its invariant law decay in time.

**Setting.** Fix $K\in\mathbb{Z}_{>0}$. Let $X^{(K)}$ be the density-dependent birth–death process on $\{0,1,2,\dots\}$ with rates $Kb(n/K)$, $Kd(n/K)$. So its birth rate is $\lambda^{(K)}_n=Kb(n/K)$ and its death rate is $\mu^{(K)}_n=Kd(n/K)$ in state $n\ge1$, where $b(0)=d(0)=0$. The process is killed at $0$, under the assumptions of the large-population spectral limit: $0$ repelling ($b'(0)>d'(0)>0$), a unique attracting positive equilibrium $x_*$ ($b(x_*)=d(x_*)$, $b'(x_*)<d'(x_*)$). Let $T_0$ be the extinction time, the first time $t>0$ with $X^{(K)}_t=0$. Let $\pi^{(K)}_1=1/\mu^{(K)}_1$ and $\pi^{(K)}_n=\lambda^{(K)}_1\cdots\lambda^{(K)}_{n-1}/(\mu^{(K)}_1\cdots\mu^{(K)}_n)$ for $n\ge2$. Let $\ell^2(\pi^{(K)})$ be the Hilbert space of sequences $(v_n)_{n\ge1}$ with $\sum_{n\ge1}|v_n|^2\pi^{(K)}_n<\infty$, with scalar product $\langle v,w\rangle_{\pi^{(K)}}=\sum_{n\ge1}\bar v_nw_n\pi^{(K)}_n$, and let $\mathbf 1=(1,1,\dots)$. The generator of the killed process, $L_Kf(n)=\lambda^{(K)}_n\big(f(n+1)-f(n)\big)+\mu^{(K)}_n\big(f(n-1)\mathbf 1_{\{n>1\}}-f(n)\big)$, is self-adjoint in $\ell^2(\pi^{(K)})$ and has a discrete spectrum of simple negative eigenvalues. Write $-\rho^{(K)}_0>-\rho^{(K)}_1$ for the two leading eigenvalues of the killed generator in $\ell^2(\pi^{(K)})$, and $\psi^{(K)}_0$ for the leading normalized (real) eigenvector, so $\|\psi^{(K)}_0\|_{\ell^2(\pi^{(K)})}=1$. The quasi-stationary distribution is $\nu^{(K)}(\{n\})=\pi^{(K)}_n\psi^{(K)}_0(n)/\langle\psi^{(K)}_0,\mathbf 1\rangle_{\pi^{(K)}}$, and $\nu^{(K)}(f)=\sum_{n\ge1}f(n)\,\nu^{(K)}(\{n\})$. The killed semigroup is $S^{(K)}_tf(n)=\mathbb{E}_n[f(X^{(K)}_t)\mathbf{1}_{\{T_0>t\}}]$.

The $Q$-process (the process conditioned never to go extinct) has semigroup $R^{(K)}_tg=e^{\rho^{(K)}_0t}(\psi^{(K)}_0)^{-1}S^{(K)}_t(g\psi^{(K)}_0)$ and invariant law $\mathfrak{m}^{(K)}(g)=\langle\psi^{(K)}_0,\mathbf 1\rangle_{\pi^{(K)}}\,\nu^{(K)}(\psi^{(K)}_0g)=\sum_n\pi^{(K)}_n\psi^{(K)}_0(n)^2g(n)$ (with $\|\psi^{(K)}_0\|_{\ell^2(\pi^{(K)})}=1$; the source prints $\mathfrak m^{(K)}(g)=\nu^{(K)}(\psi^{(K)}_0g)$, which has total mass $1/\langle\psi^{(K)}_0,\mathbf 1\rangle_{\pi^{(K)}}$). Write $\|g\|$ for the norm of $g$ in $\ell^2(\mathfrak{m}^{(K)})$, the space of sequences $g$ with $\sum_n\pi^{(K)}_n\psi^{(K)}_0(n)^2|g(n)|^2<\infty$.

**Proposition.** Fix $K$. Like the relaxation of the killed semigroup to the quasi-stationary distribution, $Q$-process correlations decay at the same rate: for $g_1,g_2\in\ell^2(\mathfrak{m}^{(K)})$, and all $t>0$,

$$\Big|\int R^{(K)}_tg_1\,g_2\,d\mathfrak{m}^{(K)}-\int g_1\,d\mathfrak{m}^{(K)}\int g_2\,d\mathfrak{m}^{(K)}\Big|\le\|g_1\|\,\|g_2\|\,e^{-(\rho^{(K)}_1-\rho^{(K)}_0)t}.$$

## Depends on

None.

## Proof depends on

- [Relaxation to quasi-stationarity at the gap rate](relaxation-to-quasi-stationarity-at-the-gap-rate.md)

## Expansion

The $Q$-process statement follows by the Doob $h$-transform with $h=\psi^{(K)}_0$, which is an isometry from $\ell^2(\mathfrak{m}^{(K)})$ onto $\ell^2(\pi^{(K)})$, $g\mapsto\psi^{(K)}_0g$.

## Sources

- J. -r. Chazottes, P. Collet and S. Méléard, "Large population limit of the spectrum of killed birth-and-death processes", Journal of Functional Analysis 285 (2023), 110092, <https://doi.org/10.1016/j.jfa.2023.110092>; numbering as in arXiv:2204.10748: Proposition 1.4 (Section 1.5).
