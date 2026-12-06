# Convexity of the total synaptic cost in h

This page concerns power-law synaptic costs in a recurrent rate network. It views these costs as functions of the coordinates $h$ of the weight rescalings that keep the network's input-output map. It asks about the shape of the total cost in these coordinates and about its gradient.

**Model.** A recurrent rate network of $N$ neurons evolves as

$$\tau\dot x=-x+J\phi(x)+W_{\mathrm{in}}u(t),\qquad y=W_{\mathrm{out}}x,\qquad x(0)=0,$$

with neural activity $x\in\mathbb R^N$, input $u(t)$, output $y(t)$, time constant $\tau>0$, recurrent weight matrix $J$ ($J_{ij}$ is the synapse from neuron $j$ to neuron $i$), weight configuration $W=(W_{\mathrm{in}},J,W_{\mathrm{out}})$ and a positively homogeneous activation applied componentwise, $\phi(\alpha x)=\alpha\phi(x)$ for all $\alpha>0$ (linear or rectified linear units). For $h\in\mathbb R^N$ and $H=\mathrm{diag}(h)$ define

$$\pi_h(W)=\big(e^{-H}W_{\mathrm{in}},\ e^{-H}Je^{H},\ W_{\mathrm{out}}e^{H}\big),$$

which rescales each existing synapse $J_{ij}\mapsto e^{h_j-h_i}J_{ij}$ by a positive factor. Fix an initial configuration $W^0$ with recurrent matrix $J^0$. Its task-preserving manifold is the set of configurations $\pi_h(W^0)$, $h\in\mathbb R^N$.

**Synaptic costs.** Let $c_{ij}=\alpha_{ij}|J_{ij}|^p$ with $\alpha_{ij}\ge0$, $p>0$ (for robustness to activity noise, $p=2$ and $\alpha_{ij}$ is a variance of the neuronal gain). Here $J$ is the recurrent matrix of $\pi_h(W^0)$, and $c^0_{ij}=\alpha_{ij}|J^0_{ij}|^p$ are the initial costs, at $h=0$.

**Proposition.** On the task-preserving manifold $c_{ij}=c^0_{ij}e^{p(h_j-h_i)}$, so the total cost $C(h)=\sum_{ij}c_{ij}$ is convex in $h$, and

$$\frac{\partial C}{\partial h_k}=p\Big(\sum_i c_{ik}-\sum_j c_{kj}\Big).$$

## Sources

- Stock CH, Harvey SE, Ocko SA, Ganguli S, "Synaptic balancing: A biologically plausible local learning rule that provably increases neural network noise robustness without sacrificing task performance", PLoS Comput Biol (2022), Proposition 2 and the power-law costs of Eq. (23), <https://doi.org/10.1371/journal.pcbi.1010418>, PMCID PMC9522011.
