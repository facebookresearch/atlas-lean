# Schnakenberg Cycle Decomposition of Entropy Production

For an irreducible Markov jump process on a finite graph in its steady state, the entropy production rate equals the sum over fundamental cycles of chord current times cycle affinity, and it vanishes exactly when every cycle affinity vanishes, that is, under detailed balance.

Let $V$ be a finite set and $w(a\to b)\ge0$, $a\ne b$, transition rates with $w(a\to b)>0$ iff $w(b\to a)>0$, such that the undirected graph $\mathcal{G}=(V,E)$ with $E=\{\{a,b\}:w(a\to b)>0\}$ is connected. Let $\pi$ be the unique stationary distribution, so $\pi(a)>0$ for all $a$. For an oriented edge $a\to b$ set the steady current $J(a\to b)=\pi(a)w(a\to b)-\pi(b)w(b\to a)$ and the entropy production rate

$$
\sigma=\frac12\sum_{a\ne b,\ \{a,b\}\in E}J(a\to b)\ln\frac{\pi(a)w(a\to b)}{\pi(b)w(b\to a)}\ \ge0 .
$$

Fix a spanning tree $\mathcal{T}$ of $\mathcal{G}$ and orient each chord $e_{k}=(a_{k}\to b_{k})$, $k=1,\dots,m$, of $E\setminus\mathcal{T}$. Let $C_{k}$ be the fundamental cycle consisting of $e_{k}$ followed by the unique path in $\mathcal{T}$ from $b_{k}$ to $a_{k}$, oriented consistently, and define the cycle affinity

$$
\mathcal{A}_{k}=\ln\prod_{(a\to b)\in C_{k}}\frac{w(a\to b)}{w(b\to a)} .
$$

Then

$$
\sigma=\sum_{k=1}^{m}J(e_{k})\,\mathcal{A}_{k},
$$

and the following are equivalent: $\sigma=0$; $J(a\to b)=0$ for every edge (detailed balance); $\mathcal{A}_{k}=0$ for every $k$. If $\mathcal{G}$ is a tree ($m=0$), the sum is empty and $\sigma=0$.

## Context

Schnakenberg's network theory identifies cycle affinities as the thermodynamic forces of a master equation and is the standard framework for the thermodynamics of enzyme kinetics, molecular motors and chemical reaction networks.

## Depends on

None.

## Proof depends on

None.

## Expansion

Stationarity is Kirchhoff's current law at every vertex, so the current on each tree edge is the signed sum of the chord currents of the fundamental cycles through it. Split each logarithm into $\ln(w(a\to b)/w(b\to a))$ plus the gradient term $\ln\pi(a)-\ln\pi(b)$; the gradient terms telescope to zero around each cycle, and regrouping by cycles yields the formula. For the equivalences: each summand in $\sigma$ is nonnegative and vanishes iff the current vanishes; zero currents give vanishing affinities by telescoping; conversely, vanishing fundamental affinities give vanishing affinity on every cycle (fundamental cycles span the cycle space), and Kolmogorov's criterion yields detailed balance. Key sub-lemmas: the fundamental-cycle basis of the cycle space of a connected graph, the tree-edge current decomposition, and Kolmogorov's criterion.

## Sources

- [J. Schnakenberg, Network theory of microscopic and macroscopic behavior of master equation systems, Rev. Mod. Phys. 48 (1976) 571-585](https://doi.org/10.1103/RevModPhys.48.571)
