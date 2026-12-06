# Balance condition characterizes cost minimizers

This page concerns the total power-law synaptic cost of a recurrent rate network over the weight rescalings that keep its input-output map. It asks which configurations on this manifold minimize the total cost, in terms of the incoming and outgoing synaptic costs of each neuron.

**Model.** A recurrent rate network of $N$ neurons evolves as

$$\tau\dot x=-x+J\phi(x)+W_{\mathrm{in}}u(t),\qquad y=W_{\mathrm{out}}x,\qquad x(0)=0,$$

with neural activity $x\in\mathbb R^N$, input $u(t)$, output $y(t)$, time constant $\tau>0$, recurrent weight matrix $J$ ($J_{ij}$ is the synapse from neuron $j$ to neuron $i$), weight configuration $W=(W_{\mathrm{in}},J,W_{\mathrm{out}})$ and a positively homogeneous activation applied componentwise, $\phi(\alpha x)=\alpha\phi(x)$ for all $\alpha>0$ (linear or rectified linear units). For $h\in\mathbb R^N$ and $H=\mathrm{diag}(h)$ define

$$\pi_h(W)=\big(e^{-H}W_{\mathrm{in}},\ e^{-H}Je^{H},\ W_{\mathrm{out}}e^{H}\big),$$

which rescales each existing synapse $J_{ij}\mapsto e^{h_j-h_i}J_{ij}$ by a positive factor. Fix an initial configuration $W^0$. Its task-preserving manifold is the set of configurations $\pi_h(W^0)$, $h\in\mathbb R^N$.

**Synaptic costs.** Let $c_{ij}=\alpha_{ij}|J_{ij}|^p$ with $\alpha_{ij}\ge0$, $p>0$, where $J$ is the recurrent matrix of the configuration, and let $C=\sum_{ij}c_{ij}$ be the total cost. On the task-preserving manifold, $C=C(h)$ is the total cost of $\pi_h(W^0)$.

**Proposition (balance condition).** A configuration minimizes $C$ on the task-preserving manifold iff, for every neuron $k$,

$$\sum_i c_{ik}=\sum_j c_{kj}.$$

## Expansion

The balanced matrix is the classical diagonal-similarity balancing of a nonnegative matrix.

## Sources

- Stock CH, Harvey SE, Ocko SA, Ganguli S, "Synaptic balancing: A biologically plausible local learning rule that provably increases neural network noise robustness without sacrificing task performance", PLoS Comput Biol (2022), section "Strongly connected networks attain balanced equilibrium", Eq. (21), <https://doi.org/10.1371/journal.pcbi.1010418>, PMCID PMC9522011.
