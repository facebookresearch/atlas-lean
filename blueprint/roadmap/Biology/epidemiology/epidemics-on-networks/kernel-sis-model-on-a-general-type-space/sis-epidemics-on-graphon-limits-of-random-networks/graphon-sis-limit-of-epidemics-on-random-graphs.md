# Graphon SIS limit of epidemics on random graphs

An SIS epidemic spreads on a random graph of $n$ individuals. Each individual has a feature, and the edges, infection rates and recovery rates depend on the features. The question is how the empirical measure of features and states behaves when $n$ tends to infinity, for dense graphs and for sparse graphs whose mean degree diverges.

**Model.** Nodes $i\le n$ carry features $x_i$ in a space $\mathbb{X}$ (metric, separable and complete) with empirical distribution $\mu^{(n)}=\frac1n\sum_i\delta_{x_i}$, where $\delta$ denotes a Dirac mass. Edges $\{i,j\}$ are present independently with probability $w^{(n)}_E(x_i,x_j)$; along an edge an infected node infects a susceptible neighbour at rate $w^{(n)}_I(x_i,x_j)$, and infected nodes recover at rate $\gamma^{(n)}(x_i)$. Each node $i$ has a state $E_i(t)\in\{S,I\}$ (susceptible or infected) at time $t$. The state is the empirical measure $\eta^{(n)}_t=\frac1n\sum_i\delta_{(x_i,E_i(t))}$ on $\mathbb{X}\times\{S,I\}$, a pure-jump Markov process given the features and the graph when the features $x_i$ are pairwise distinct. Its paths lie in the Skorokhod space of càdlàg functions from $\mathbb{R}_+$ to the probability measures on $\mathbb{X}\times\{S,I\}$. Define the effective transmission kernel

$$w^{(n)}(x,y)=n\,w^{(n)}_E(x,y)\,w^{(n)}_I(x,y)$$

and $\mathcal{I}_n(g)=\mathbb{E}\int g\,d\mu^{(n)}\otimes d\mu^{(n)}$, the expected average of a function $g$ on $\mathbb{X}^2$ over all pairs of features. Write $a\wedge b$ for the minimum of $a$ and $b$, and $\mu^{\otimes2}=\mu\otimes\mu$.

**Assumptions.** $\eta^{(n)}_0\to\eta_0$ in probability, where $\eta_0$ is deterministic, $\eta_0(dx,de)=\mu(dx)\big((1-u_0(x))\,\delta_S(de)+u_0(x)\,\delta_I(de)\big)$ with $\mu$ a probability measure on $\mathbb{X}$ and $u_0:\mathbb{X}\to[0,1]$ measurable; $w^{(n)}\to w$ and $\gamma^{(n)}\to\gamma$ uniformly, with $w$ bounded and $\mu^{\otimes2}$-a.e. continuous and $\gamma$ bounded and $\mu$-a.e. continuous; and the per-edge infection rate vanishes on average,

$$\mathcal{I}_n\big(w^{(n)}_I\wedge1\big)\to0 .$$

For $w^{(n)}_E=\kappa_nw$ this is $n\kappa_n\to\infty$: the mean degree, hence the number of edges per node, diverges (dense graphs and sparse graphs with $\gg n$ edges, but not graphs with $O(n)$ edges).

**Theorem.** Under these assumptions, $\eta^{(n)}$ converges in probability in Skorokhod space to the deterministic continuous process

$$\eta_t(dx,de)=\mu(dx)\big((1-u(t,x))\,\delta_S(de)+u(t,x)\,\delta_I(de)\big),$$

where $\mu$ is the feature marginal of $\eta_0$ and $u$ is the unique solution of the graphon SIS equation

$$\partial_tu(t,x)=(1-u(t,x))\int_{\mathbb{X}}u(t,y)\,w(x,y)\,\mu(dy)-\gamma(x)u(t,x),\qquad u(0,\cdot)=u_0 .$$

## Expansion

On the complete graph with infection rate $w^{(n)}_Ew^{(n)}_I$ per pair, the infection pressure on node $i$ is $\frac1n\sum_jw^{(n)}(x_i,x_j)\mathbf{1}_{E_j=I}$, which converges to the integral term, and standard martingale and tightness arguments give the integro-differential limit. The epidemic on the random graph stays close to this complete-graph epidemic when $\mathcal{I}_n(w^{(n)}_I\wedge1)\to0$. When degrees stay bounded this error does not vanish, which is why very sparse graphs need a different (local, not mean-field) limit.

## Sources

- Jean-François Delmas, Paolo Frasca, Federica Garin, Viet Chi Tran, Aurélien Velleret and Pierre-André Zitt, "Individual-based SIS models on (not so) dense large random networks", Latin American Journal of Probability and Mathematical Statistics 21 (2024), 1375, <https://doi.org/10.30757/alea.v21-52>; numbering as in arXiv:2302.13385: Theorem 2.7.
