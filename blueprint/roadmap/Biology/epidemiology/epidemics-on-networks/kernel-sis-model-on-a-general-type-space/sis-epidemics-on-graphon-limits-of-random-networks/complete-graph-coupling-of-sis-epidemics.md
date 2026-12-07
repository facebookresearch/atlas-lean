# Complete-graph coupling of SIS epidemics

An SIS epidemic on a random graph with feature-dependent edges and rates is compared with an SIS epidemic on the complete graph, where each pair gets the mean infection rate of the random graph. The question is how far apart the two epidemics are in total variation, uniformly over a finite time interval.

**Model.** Nodes $i\le n$ carry features $x_i$ in a space $\mathbb{X}$ (metric, separable and complete) with empirical distribution $\mu^{(n)}=\frac1n\sum_i\delta_{x_i}$, where $\delta$ denotes a Dirac mass. Edges $\{i,j\}$ are present independently with probability $w^{(n)}_E(x_i,x_j)$; along an edge an infected node infects a susceptible neighbour at rate $w^{(n)}_I(x_i,x_j)$, and infected nodes recover at rate $\gamma^{(n)}(x_i)$. Each node $i$ has a state $E_i(t)\in\{S,I\}$ (susceptible or infected) at time $t$. The state is the empirical measure $\eta^{(n)}_t=\frac1n\sum_i\delta_{(x_i,E_i(t))}$ on $\mathbb{X}\times\{S,I\}$, a pure-jump Markov process given the features and the graph when the features $x_i$ are pairwise distinct. Define the effective transmission kernel

$$w^{(n)}(x,y)=n\,w^{(n)}_E(x,y)\,w^{(n)}_I(x,y)$$

and $\mathcal{I}_n(g)=\mathbb{E}\int g\,d\mu^{(n)}\otimes d\mu^{(n)}$, the expected average of a function $g$ on $\mathbb{X}^2$ over all pairs of features. Write $a\wedge b$ for the minimum of $a$ and $b$, and $\mu^{\otimes2}=\mu\otimes\mu$.

**Coupled epidemic.** $\tilde\eta^{(n)}$ is the empirical measure of an SIS epidemic of the same $n$ individuals with the same features on the complete graph (connection density $1$, so every pair is connected), with infection rate $w^{(n)}_Iw^{(n)}_E$ per pair, the same recovery rate $\gamma^{(n)}$ and the same initial condition $\tilde\eta^{(n)}_0=\eta^{(n)}_0$. It is built on the same probability space as $\eta^{(n)}$. $\|\cdot\|_{TV}$ is the total-variation norm of signed measures on $\mathbb{X}\times\{S,I\}$, and $\mathbb{E}$ is the expectation over the features, the graph and the epidemic events.

**Assumptions.** $\eta^{(n)}_0\to\eta_0$ in probability, where $\eta_0$ is deterministic, $\eta_0(dx,de)=\mu(dx)\big((1-u_0(x))\,\delta_S(de)+u_0(x)\,\delta_I(de)\big)$ with $\mu$ a probability measure on $\mathbb{X}$ and $u_0:\mathbb{X}\to[0,1]$ measurable; and $w^{(n)}\to w$ and $\gamma^{(n)}\to\gamma$ uniformly, with $w$ bounded and $\mu^{\otimes2}$-a.e. continuous and $\gamma$ bounded and $\mu$-a.e. continuous.

**Proposition.** Under these assumptions, for every $T\ge0$ and every $n$ there is a coupling with an epidemic on the complete graph with infection rate $w^{(n)}_Iw^{(n)}_E$ such that $\mathbb{E}\sup_{t\le T}\|\eta^{(n)}_t-\tilde\eta^{(n)}_t\|_{TV}\le C_T\,\mathcal{I}_n(w^{(n)}_I\wedge1)$, where $\tilde\eta^{(n)}$ is the coupled epidemic above and $C_T$ is a finite constant independent of $n$.

## Expansion

The random graph replaces the deterministic rate $w_Ew_I$ by the random rate $\mathbf{1}_{\{i\sim j\}}w_I$ with the same mean; the coupling thins or adds infection events edge by edge, and the probability that the two epidemics differ at a given infection attempt is bounded by $w_I\wedge1$, giving the total-variation bound. When degrees stay bounded this error does not vanish.

## Sources

- Jean-François Delmas, Paolo Frasca, Federica Garin, Viet Chi Tran, Aurélien Velleret and Pierre-André Zitt, "Individual-based SIS models on (not so) dense large random networks", Latin American Journal of Probability and Mathematical Statistics 21 (2024), 1375, <https://doi.org/10.30757/alea.v21-52>; numbering as in arXiv:2302.13385: Proposition 3.5.
