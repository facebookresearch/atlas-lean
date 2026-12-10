# Large-population limit of the spectral gap

This page concerns the gap between the two leading eigenvalues of the generator of a density-dependent birth–death process killed at $0$. It asks how this gap behaves as the scaling parameter $K$ tends to infinity, while the extinction rate becomes very small.

**Setting.** For $K\in\mathbb{Z}_{>0}$, let $X^{(K)}$ be the density-dependent birth–death process on $\{0,1,2,\dots\}$ with rates $Kb(n/K)$, $Kd(n/K)$. So its birth rate is $\lambda^{(K)}_n=Kb(n/K)$ and its death rate is $\mu^{(K)}_n=Kd(n/K)$ in state $n\ge1$, where $b(0)=d(0)=0$. The process is killed at $0$, under the assumptions of the large-population spectral limit: $0$ repelling ($b'(0)>d'(0)>0$), a unique attracting positive equilibrium $x_*$ ($b(x_*)=d(x_*)$, $b'(x_*)<d'(x_*)$). Let $\pi^{(K)}_1=1/\mu^{(K)}_1$ and $\pi^{(K)}_n=\lambda^{(K)}_1\cdots\lambda^{(K)}_{n-1}/(\mu^{(K)}_1\cdots\mu^{(K)}_n)$ for $n\ge2$. Let $\ell^2(\pi^{(K)})$ be the Hilbert space of sequences $(v_n)_{n\ge1}$ with $\sum_{n\ge1}|v_n|^2\pi^{(K)}_n<\infty$. The generator of the killed process, $L_Kf(n)=\lambda^{(K)}_n\big(f(n+1)-f(n)\big)+\mu^{(K)}_n\big(f(n-1)\mathbf 1_{\{n>1\}}-f(n)\big)$, is self-adjoint in $\ell^2(\pi^{(K)})$ and has a discrete spectrum of simple negative eigenvalues. Write $-\rho^{(K)}_0>-\rho^{(K)}_1$ for the two leading eigenvalues of this killed generator. The number $\rho^{(K)}_0$ is the extinction rate.

**Theorem.** Under these assumptions,

$$\lim_{K\to\infty}\big(\rho^{(K)}_1-\rho^{(K)}_0\big)=\min\big\{b'(0)-d'(0),\ d'(x_*)-b'(x_*)\big\}>0 .$$

So, although the extinction rate $\rho^{(K)}_0$ is exponentially small in $K$, the gap does not close (an earlier general bound only gave a gap of order $1/\log K$). Because the spectral gap is the inverse of the relaxation time to the quasi-stationary distribution, relaxation times to quasi-stationarity converge to a finite limit as $K\to\infty$.

**Examples.** Logistic, $b=\lambda x$, $d=x(\mu+x)$, $\lambda>\mu$: gap $\to\lambda-\mu$. Ayala–Gilpin–Ehrenfeld, $d=x(\mu+x^\theta)$ with $\theta\in(0,1)$: gap $\to\theta(\lambda-\mu)$. Smith's model, $b=\lambda x/(1+x)$, $d=x(\mu+x)/(1+x)$: gap $\to(\lambda-\mu)/(1+\lambda-\mu)$. Here $\lambda>\mu>0$ are constants.

## Depends on

- [Large-population limit of the spectrum of a killed birth–death process](large-population-limit-of-the-spectrum-of-a-killed-birth-death-process.md)

## Proof depends on

- [Large-population limit of the spectrum of a killed birth–death process](large-population-limit-of-the-spectrum-of-a-killed-birth-death-process.md)

## Expansion

The limiting spectrum is $\{0\}\cup S_1\cup S_2$ with $S_1=(d'(x_*)-b'(x_*))\mathbb{Z}_{\ge0}$ and $S_2=(b'(0)-d'(0))\mathbb{Z}_{>0}$; its smallest nonzero point is the minimum of the two slopes, which is the limit of $\rho_1-\rho_0$ because $\rho_0\to0$. The slower of two mechanisms sets the relaxation: Ornstein–Uhlenbeck relaxation of fluctuations around $Kx_*$, or the decay of a near-extinction excursion governed by the linearized branching process.

## Sources

- J. -r. Chazottes, P. Collet and S. Méléard, "Large population limit of the spectrum of killed birth-and-death processes", Journal of Functional Analysis 285 (2023), 110092, <https://doi.org/10.1016/j.jfa.2023.110092>; numbering as in arXiv:2204.10748: Corollary 1.3 (Section 1.5).
