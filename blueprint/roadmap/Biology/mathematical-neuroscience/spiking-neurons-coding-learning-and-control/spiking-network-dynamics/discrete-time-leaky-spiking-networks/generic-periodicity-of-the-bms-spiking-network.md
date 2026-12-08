# Generic periodicity of the BMS spiking network

This page is about how the Beslon–Mazet–Soula (BMS) discrete-time spiking network depends on its synaptic weights and external currents. It asks how large the set of parameters is for which the limit set of the dynamics touches the firing threshold. It also asks what the dynamics looks like for typical parameters.

**Model (BMS).** Fix $N$ neurons, a synaptic weight matrix $W=(W_{ij})$, a threshold $\theta>0$, a leak $\gamma\in[0,1)$ and constant external currents $I^{\mathrm{ext}}_i$. With $Z(x)=\mathbf 1_{\{x\ge\theta\}}$ the firing indicator, membrane potentials evolve synchronously in discrete time by

$$
V_i(t+1)=\gamma V_i(t)\big(1-Z[V_i(t)]\big)+\sum_{j=1}^N W_{ij}Z[V_j(t)]+I^{\mathrm{ext}}_i,\qquad i=1,\dots,N .
$$

Write $F$ for the map $V(t)\mapsto V(t+1)$ and $V(t)=F^t(V)$ for the orbit of an initial state $V$. The firing pattern at time $t$ is $\eta(t)=(Z[V_1(t)],\dots,Z[V_N(t)])\in\{0,1\}^N$, and the spike train of an orbit is its sequence of firing patterns. The singularity set is $\mathcal S=\{V:\ V_i=\theta\ \text{for some } i\}$.

Let $\mathcal M\subset\mathbb R^N$ be the absorbing phase space. This is a compact domain with $F(\mathcal M)\subset\mathcal M$ that every orbit eventually enters. Let $\Omega$ be its $\omega$-limit set, which is the set of accumulation points of orbits that start in $\mathcal M$. Its distance to the threshold is $d(\Omega,\mathcal S)=\inf_{V\in\Omega}\inf_{t\ge0}\min_i|V_i(t)-\theta|$. Both $\Omega$ and $d(\Omega,\mathcal S)$ depend on the parameters $(W,I^{\mathrm{ext}})$. Following the source, these parameters range over a compact set $\mathcal H\subset\mathbb R^{N^2+N}$. A subset of $\mathcal H$ is non-generic in Lebesgue measure if it has zero Lebesgue measure. It is non-generic topologically if it is contained in the complement of a countable intersection of open dense sets. The "edge of chaos" is the region of parameters where $d(\Omega,\mathcal S)$ is zero or very small.

**Theorem (genericity; Cessac 2007, section on two theorems about the structure of the ω-limit set).** The set of parameters $(W,I^{\mathrm{ext}})$ for which $d(\Omega,\mathcal S)=0$ is non-generic, both topologically (contained in the complement of a countable intersection of open dense sets) and in Lebesgue measure. Hence for generic parameters the BMS network is eventually periodic: a finite automaton whose spike train is a deterministic function of finitely many past firing patterns, although periods and transients can be astronomically long near the edge of chaos.

## Proof sketch

A configuration with $d(\Omega,\mathcal S)=0$ requires some orbit to land exactly on, or accumulate on, the hyperplanes $V_i=\theta$. Along a fixed pattern sequence, $V_i(t)$ is an explicit affine function of $(W,I^{\mathrm{ext}})$. So this imposes countably many codimension-one conditions on the parameters, which is a meagre, null set.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Theorem TGenA in section "Asymptotic dynamics" (two theorems about the structure of the ω-limit set), <https://doi.org/10.48550/arXiv.0706.0077>.
