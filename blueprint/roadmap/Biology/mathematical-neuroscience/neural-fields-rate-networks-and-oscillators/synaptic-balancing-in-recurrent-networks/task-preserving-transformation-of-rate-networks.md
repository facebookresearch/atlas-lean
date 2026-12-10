# Task-preserving transformation of rate networks

This page concerns a recurrent rate network with a positively homogeneous activation and a family of positive rescalings of its weights. It asks how the output and the hidden states of a rescaled network compare with those of the original network when both receive the same input.

**Model.** A recurrent rate network of $N$ neurons evolves as

$$\tau\dot x=-x+J\phi(x)+W_{\mathrm{in}}u(t),\qquad y=W_{\mathrm{out}}x,\qquad x(0)=0,$$

with neural activity $x\in\mathbb R^N$, input $u(t)$, output $y(t)$, time constant $\tau>0$, recurrent weight matrix $J$ ($J_{ij}$ is the synapse from neuron $j$ to neuron $i$), weight configuration $W=(W_{\mathrm{in}},J,W_{\mathrm{out}})$ and a positively homogeneous activation applied componentwise, $\phi(\alpha x)=\alpha\phi(x)$ for all $\alpha>0$ (linear or rectified linear units). For $h\in\mathbb R^N$ and $H=\mathrm{diag}(h)$ define

$$\pi_h(W)=\big(e^{-H}W_{\mathrm{in}},\ e^{-H}Je^{H},\ W_{\mathrm{out}}e^{H}\big),$$

which rescales each existing synapse $J_{ij}\mapsto e^{h_j-h_i}J_{ij}$ by a positive factor and preserves signs, the wiring diagram and the spectrum of $J$.

**Proposition (task preservation).** For every input $u$ and every $h$, the networks with weights $W$ and $\pi_h(W)$ produce the same output trajectory $y(t)$; their hidden states are related by $\tilde x=e^{-H}x$, where $x$ is the hidden state of the network with weights $W$ and $\tilde x$ that of the network with weights $\pi_h(W)$.

## Expansion

Substituting $\tilde x=e^{-H}x$ and using $\phi(e^{-H}x)=e^{-H}\phi(x)$ componentwise, $\tau\dot{\tilde x}=-\tilde x+e^{-H}Je^{H}e^{-H}\phi(x)+e^{-H}W_{\mathrm{in}}u$, and the output $W_{\mathrm{out}}e^{H}\tilde x=W_{\mathrm{out}}x$ is unchanged.

## Sources

- Stock CH, Harvey SE, Ocko SA, Ganguli S, "Synaptic balancing: A biologically plausible local learning rule that provably increases neural network noise robustness without sacrificing task performance", PLoS Comput Biol (2022), Proposition 1 (Task-preserving transformation), <https://doi.org/10.1371/journal.pcbi.1010418>, PMCID PMC9522011.
