# Asymptotic trichotomy of the BMS spiking network

This page is about the long-time behaviour of the Beslon–Mazet–Soula (BMS) discrete-time spiking network with fixed synaptic weights and external currents. It asks which kinds of asymptotic dynamics the network can have. The regimes are sorted by how the largest asymptotic potential, and the distance from the limit set to the firing threshold, compare with the threshold.

**Model (BMS).** Fix $N$ neurons, a synaptic weight matrix $W=(W_{ij})$, a threshold $\theta>0$, a leak $\gamma\in[0,1)$ and constant external currents $I^{\mathrm{ext}}_i$. With $Z(x)=\mathbf 1_{\{x\ge\theta\}}$ the firing indicator, membrane potentials evolve synchronously in discrete time by

$$
V_i(t+1)=\gamma V_i(t)\big(1-Z[V_i(t)]\big)+\sum_{j=1}^N W_{ij}Z[V_j(t)]+I^{\mathrm{ext}}_i,\qquad i=1,\dots,N .
$$

Write $F$ for the map $V(t)\mapsto V(t+1)$ and $V(t)=F^t(V)$ for the orbit of an initial state $V$. A neuron that fires is reset, so its leaky memory is erased, and every neuron receives the synaptic input of the neurons that fired. The firing pattern at time $t$ is $\eta(t)=(Z[V_1(t)],\dots,Z[V_N(t)])\in\{0,1\}^N$. The **raster plot** of an orbit is its sequence of firing patterns $\eta(0),\eta(1),\dots$. On each cell of the partition by firing pattern $\eta$ the map is affine with diagonal linear part $\gamma(1-\eta_i)$, hence a contraction. The only source of complexity is the singularity set $\mathcal S=\{V:\ V_i=\theta\ \text{for some } i\}$.

Let $\mathcal M\subset\mathbb R^N$ be the absorbing phase space. This is a compact domain with $F(\mathcal M)\subset\mathcal M$ that every orbit eventually enters. Let $\Omega$ be its $\omega$-limit set, which is the set of accumulation points of orbits that start in $\mathcal M$. Its distance to the threshold is $d(\Omega,\mathcal S)=\inf_{V\in\Omega}\inf_{t\ge0}\min_i|V_i(t)-\theta|$. The largest asymptotic potential is $V^{\sup}=\max_i\sup_{V\in\mathcal M}\limsup_{t\to\infty}V_i(t)$. An orbit is a **ghost orbit** if some neuron $i$ never fires along it but $\limsup_t V_i(t)=\theta$.

A small ball of states around an orbit is contracted by the factor $\gamma$ at each step while it does not meet $\mathcal S$. When the ball crosses $\mathcal S$, the map can send states at an arbitrarily small distance to states a finite distance apart, because the neurons that fire are reset and add their synaptic weights to the other neurons. This effect is the **weak form of sensitivity to initial conditions**. It needs a threshold crossing that produces a jump of nonzero size, so a zero distance $d(\Omega,\mathcal S)=0$ alone does not guarantee it.

**Theorem (asymptotic trichotomy; Cessac 2007, section on the general structure of the asymptotic dynamics).** Exactly one of the following holds.

1. **Neural death:** $V^{\sup}<\theta$. Then $V^{\sup}=\max_i I^{\mathrm{ext}}_i/(1-\gamma)$, $d(\Omega,\mathcal S)=\theta-V^{\sup}$, and $\Omega$ is a single fixed point with all neurons quiescent.
2. **Stable periodic regime:** $d(\Omega,\mathcal S)>0$ and $V^{\sup}>\theta$. Then $\Omega$ is a finite union of stable periodic orbits of finite period, and each orbit is coded one-to-one by its raster plot.
3. **Unstable periodic regime ("edge of chaos"):** $d(\Omega,\mathcal S)=0$, which forces $V^{\sup}\ge\theta$. Then $\Omega$ may contain ghost orbits, and the system can show a weak form of sensitivity to initial conditions where a threshold crossing produces a jump of nonzero size.

## Proof sketch

If $V^{\sup}<\theta$, no neuron fires asymptotically, and the affine contraction $V_i\mapsto\gamma V_i+I^{\mathrm{ext}}_i$ converges to $I^{\mathrm{ext}}_i/(1-\gamma)$. When the asymptotic dynamics stays a positive distance from the threshold, small perturbations never change the firing pattern. So nearby orbits share raster plots, and the contraction collapses each admissible pattern sequence onto a periodic orbit. Finitely many patterns are admissible because a neuron that fires has its past erased.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Theorem TStructA in section "Asymptotic dynamics" (general structure of the asymptotic dynamics), <https://doi.org/10.48550/arXiv.0706.0077>.
