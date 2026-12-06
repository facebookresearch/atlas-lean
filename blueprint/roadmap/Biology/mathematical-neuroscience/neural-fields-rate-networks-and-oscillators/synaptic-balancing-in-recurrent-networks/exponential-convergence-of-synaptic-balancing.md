# Exponential convergence of synaptic balancing

This page concerns synaptic balancing, a local plasticity rule that moves a recurrent rate network along the weight rescalings that keep its input-output map. It asks when this rule, started from the original weights, converges, and to which configuration.

**Model.** A recurrent rate network of $N$ neurons evolves as

$$\tau\dot x=-x+J\phi(x)+W_{\mathrm{in}}u(t),\qquad y=W_{\mathrm{out}}x,\qquad x(0)=0,$$

with neural activity $x\in\mathbb R^N$, input $u(t)$, output $y(t)$, time constant $\tau>0$, recurrent weight matrix $J$ ($J_{ij}$ is the synapse from neuron $j$ to neuron $i$), weight configuration $W=(W_{\mathrm{in}},J,W_{\mathrm{out}})$ and a positively homogeneous activation applied componentwise, $\phi(\alpha x)=\alpha\phi(x)$ for all $\alpha>0$ (linear or rectified linear units). For $h\in\mathbb R^N$ and $H=\mathrm{diag}(h)$ define

$$\pi_h(W)=\big(e^{-H}W_{\mathrm{in}},\ e^{-H}Je^{H},\ W_{\mathrm{out}}e^{H}\big),$$

which rescales each existing synapse $J_{ij}\mapsto e^{h_j-h_i}J_{ij}$ by a positive factor. Fix an initial configuration $W^0$ with recurrent matrix $J^0$. Its task-preserving manifold is the set of configurations $\pi_h(W^0)$, $h\in\mathbb R^N$.

**Synaptic costs.** Let $c_{ij}=\alpha_{ij}|J_{ij}|^p$ with $\alpha_{ij}\ge0$, $p>0$, where $J$ is the recurrent matrix of $\pi_h(W^0)$. The initial costs are $c^0_{ij}=\alpha_{ij}|J^0_{ij}|^p$, at $h=0$, and $C(h)=\sum_{ij}c_{ij}$ is the total cost.

*Synaptic balancing* is the gradient flow $\dot h_k=-\big(\sum_i c_{ik}-\sum_j c_{kj}\big)$, a local rule: each neuron compares the total cost of its incoming and outgoing synapses and rescales them reciprocally. A configuration is *balanced* if, for every neuron $k$, $\sum_i c_{ik}=\sum_j c_{kj}$. The cost matrix $(c^0_{ij})$ is *strongly connected* if, for every pair of neurons $i$ and $j$, there is a path of synapses from $i$ to $j$, each with positive cost. $\mathbf 1$ is the all-ones vector in $\mathbb R^N$.

**Proposition (convergence).** If the initial cost matrix $(c^0_{ij})$ is strongly connected, synaptic balancing started from $h=0$ converges exponentially to the unique balanced configuration with $\mathbf 1^{\top}h=0$, which is globally exponentially stable on the task-preserving manifold.

## Expansion

The cost depends on $h$ only through differences $h_j-h_i$, so $\mathbf 1^{\top}\dot h=0$ and the flow stays on $\mathbf 1^{\top}h=0$. Since the flow does not increase $C$, each $c_{ij}\le C(0)$; along every directed edge with $c^0_{ij}>0$ this bounds $h_j-h_i$, and strong connectivity chains these bounds to confine $h$ to a compact set, where strict convexity in the directions orthogonal to $\mathbf 1$ gives a unique minimizer and exponential convergence.

## Sources

- Stock CH, Harvey SE, Ocko SA, Ganguli S, "Synaptic balancing: A biologically plausible local learning rule that provably increases neural network noise robustness without sacrificing task performance", PLoS Comput Biol (2022), Proposition 3, <https://doi.org/10.1371/journal.pcbi.1010418>, PMCID PMC9522011.
