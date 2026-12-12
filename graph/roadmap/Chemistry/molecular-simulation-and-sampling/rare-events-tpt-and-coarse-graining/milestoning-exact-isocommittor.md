# Exactness of Milestoning on Isocommittor Surfaces

Milestoning reduces a continuous Markov process to jumps between hypersurfaces with prescribed hitting distributions; it reproduces exact committor values when the milestones are isocommittor surfaces, and the exact mean first passage time when those distributions are the stationary hitting distributions.

Let $(X_t)_{t\ge0}$ be a time-homogeneous strong Markov process with continuous paths on a Polish space $E$ (for inertial dynamics, phase space). Let $M_0,\dots,M_N$ ($N\ge2$) be pairwise disjoint nonempty closed sets and $\mathcal M=\bigcup_iM_i$. For $y\in M_i$ let $\sigma$ be the first time after $0$ at which $X$ hits $\mathcal M\setminus M_i$, and assume $t(y)=\mathbb E_y\sigma<\infty$ for $y\notin M_N$; set $t\equiv0$ on $M_N$ and let $K(y,\cdot)=\mathbb P_y(X_\sigma\in\cdot)$. Let $\tau_i$ be the hitting time of $M_i$.

Given probability measures $\eta_i$ on $M_i$, the milestoning chain on $\lbrace0,\dots,N\rbrace$ has transition probabilities $K^\eta_{ij}=\int\eta_i(dy)K(y,M_j)$ and mean lifetimes $t^\eta_i=\int t d\eta_i$.

(i) If the committor $q(y)=\mathbb P_y(\tau_N<\tau_0)$ is constant on each milestone, $q=q_i$ on $M_i$, then for every choice of $(\eta_i)$ the numbers $q_i$ solve $q_i=\sum_jK^\eta_{ij}q_j$ for $0<i<N$ with $q_0=0$, $q_N=1$; if this linear system has a unique solution, milestoning returns the exact committor.

(ii) If $T(y)=\mathbb E_y\tau_N$ is finite and constant on each milestone, $T=T_i$ on $M_i$, then for every $(\eta_i)$ the numbers $T_i$ solve $T_i=t^\eta_i+\sum_jK^\eta_{ij}T_j$ for $i<N$ with $T_N=0$, so milestoning returns the exact mean first passage times whenever this system has a unique solution.

(iii) Fix a probability measure $\nu_0$ on $M_0$ and restart the process from $\nu_0$ at each hitting of $M_N$. Suppose the resulting chain of successive milestone hitting points is positive Harris recurrent with stationary law $\nu$, with $\nu(M_i)>0$ for all $i$ and $\int td\nu<\infty$, and let $\eta_i=\nu(\cdot\cap M_i)/\nu(M_i)$. If the system $T^\eta_i=t^\eta_i+\sum_jK^\eta_{ij}T^\eta_j$ ($i<N$), $T^\eta_N=0$, has a unique solution, then, with no time-scale separation assumption,

$$
T^\eta_0=\frac{\sum_{i<N}\nu(M_i)t^\eta_i}{\nu(M_N)}=\mathbb E_{\nu_0}[\tau_N].
$$

## Context

Milestoning computes long kinetic time scales of biomolecular transitions from many short trajectories run between hypersurfaces. These exactness results identify what the method's Markovian approximation needs: isocommittor milestones for splitting probabilities, and the correct stationary hitting distributions for mean first passage times and rates.

## Depends on

None.

## Proof depends on

None.

## Expansion

By the strong Markov property at $\sigma$, $q(y)=\int K(y,dy')q(y')$ for $y\in M_i$ with $0<i<N$ and $T(y)=t(y)+\int K(y,dy')T(y')$ for $y\notin M_N$; when $q$ or $T$ is constant on milestones, integrating these identities against $\eta_i$ gives the reduced equations in (i) and (ii) exactly. For (iii), stationarity $\nu K'=\nu$ of the restarted hitting-point chain projects to stationarity of $p_i=\nu(M_i)$ for the reduced chain with restart $N\to0$; positivity of all $p_i$ and uniqueness of the linear system make the reduced chain irreducible, so by the semi-Markov renewal-reward theorem its mean return time to $N$ is $\sum_ip_it^\eta_i/p_N=T^\eta_0$. On the exact side, Kac's formula and renewal-reward over cycles between successive visits to $M_N$, each starting with a restart from $\nu_0$, give $\mathbb E_{\nu_0}[\tau_N]=\int td\nu/\nu(M_N)$, and $\int_{M_i}td\nu=\nu(M_i)t^\eta_i$ closes the argument. Prerequisites: strong Markov property at hitting times, Kac's formula and renewal-reward theorems for positive Harris chains, and semi-Markov return-time formulas.

## Sources

- E. Vanden-Eijnden, M. Venturoli, Exact rate calculations by trajectory parallelization and tilting, J. Chem. Phys. 131 (2009) 044120. [doi:10.1063/1.3180821](https://doi.org/10.1063/1.3180821)
- A. K. Faradjian, R. Elber, Computing time scales from reaction coordinates by milestoning, J. Chem. Phys. 120 (2004) 10880-10889. [doi:10.1063/1.1738640](https://doi.org/10.1063/1.1738640)
- J. M. Bello-Rivas, R. Elber, Exact milestoning, J. Chem. Phys. 142 (2015) 094102. [doi:10.1063/1.4913399](https://doi.org/10.1063/1.4913399)
