# Regularized local minima are balanced

This page concerns recurrent rate networks trained by minimizing a task loss plus a power-law penalty on the recurrent weights. It asks how the local minima of this regularized loss relate to the balance between the incoming and outgoing synaptic costs of each neuron.

**Model.** A recurrent rate network of $N$ neurons evolves as

$$\tau\dot x=-x+J\phi(x)+W_{\mathrm{in}}u(t),\qquad y=W_{\mathrm{out}}x,\qquad x(0)=0,$$

with neural activity $x\in\mathbb R^N$, input $u(t)$, output $y(t)$, time constant $\tau>0$, recurrent weight matrix $J$ ($J_{ij}$ is the synapse from neuron $j$ to neuron $i$), weight configuration $W=(W_{\mathrm{in}},J,W_{\mathrm{out}})$ and a positively homogeneous activation applied componentwise, $\phi(\alpha x)=\alpha\phi(x)$ for all $\alpha>0$ (linear or rectified linear units). The input-output map of $W$ is the map from input trajectories $u$ to output trajectories $y$. A task loss is a loss that depends on $W$ only through this input-output map. The regularized loss adds to it the penalty $\sum_{ij}\alpha_{ij}|J_{ij}|^p$, with $\alpha_{ij}\ge0$ and $p>0$.

**Balance condition.** With synaptic costs $c_{ij}=\alpha_{ij}|J_{ij}|^p$, a configuration satisfies the balance condition if, for every neuron $k$, $\sum_i c_{ik}=\sum_j c_{kj}$.

**Proposition.** With synaptic costs $c_{ij}=\alpha_{ij}|J_{ij}|^p$, every local minimum of a task loss regularized by $\sum_{ij}\alpha_{ij}|J_{ij}|^p$ already satisfies the balance condition.

## Sources

- Stock CH, Harvey SE, Ocko SA, Ganguli S, "Synaptic balancing: A biologically plausible local learning rule that provably increases neural network noise robustness without sacrificing task performance", PLoS Comput Biol (2022), Proposition 4, <https://doi.org/10.1371/journal.pcbi.1010418>, PMCID PMC9522011.
