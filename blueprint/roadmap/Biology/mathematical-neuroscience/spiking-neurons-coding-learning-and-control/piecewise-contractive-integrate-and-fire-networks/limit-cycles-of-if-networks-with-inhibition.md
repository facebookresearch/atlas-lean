# Limit cycles of IF networks with inhibition

This page is about the long-time behaviour of a pulse-coupled network of leaky integrate-and-fire neurons that has an inhibitory neuron and strong interactions. It asks which sets carry the stable asymptotic dynamics of the network's return map.

**Model.** A network of $n$ identical leaky integrate-and-fire neurons with membrane potentials $V_i$ evolves below threshold $\theta > 0$ by $\dot V_i = -\gamma V_i + K$, with $\gamma > 0$, relaxing towards $\beta = K/\gamma > \theta$. When neurons reach $\theta$, the set $J$ of all neurons that fire (spontaneously or through an avalanche of instantaneous excitations, each neuron firing at most once) is reset to $0$, and every other neuron jumps by $\sum_{j\in J}H_{ji}$; $H_{ji} > 0$ is excitatory and $H_{ji} < 0$ inhibitory. Strong enough interactions means the hypotheses: (H1) potentials are bounded below by some $\alpha < 0$; (H2) a neuron receiving simultaneous excitation and inhibition fires if the excitation alone reaches threshold; (H3) $\beta < \beta_+(\alpha) = \tfrac12(\alpha + 2\theta + \sqrt{\alpha^2 + 4\theta^2})$ and $\min_{j\neq i}|H_{ji}| > \epsilon := \tfrac12\big(\sqrt{(\beta-\theta)^2 + 4(\beta-\theta)(\beta-\alpha)} - (\beta-\theta)\big)$; (H4) Dale's principle: each neuron is purely excitatory or purely inhibitory.

**Return map.** The Poincaré section is the set $\Sigma = \{\mathbf V \in [\alpha,\theta]^n : V_j = 0 \text{ for some } j\}$ of states just after a firing. The subthreshold flow is $\phi^t_i(\mathbf V) = (V_i - \beta)e^{-\gamma t} + \beta$, and the next firing time is $\bar t(\mathbf V) = \min_i \inf\{t \ge 0 : \phi^t_i(\mathbf V) \ge \theta\}$. For $\mathbf V \in \Sigma$ let $J(\mathbf V)$ be the set of neurons that fire at time $\bar t(\mathbf V)$, and let $\Sigma_J = \{\mathbf V \in \Sigma : J(\mathbf V) = J\}$. The dynamics are equivalent to the piecewise continuous return map $\rho$ on $\Sigma$, defined on each atom $\Sigma_J$ by $\rho_i(\mathbf{V}) = 0$ for $i \in J$ and $\rho_i(\mathbf{V}) = \max\{\alpha, \phi_i^{\bar t(\mathbf{V})}(\mathbf{V}) + \sum_{j\in J}H_{ji}\}$ otherwise.

**Adapted partition.** For $c \in [0,\theta]$ let $\mathcal{C}_c = \{\mathbf V \in \Sigma : \alpha \le V_i \le c \text{ for all } i\}$. Let $\bar c = \theta - \epsilon$ and $\Sigma^* = \overline{\rho(\mathcal{C}_{\bar c})}$, the closure of the image of $\mathcal C_{\bar c}$. The adapted partition of $\Sigma^*$ is $\mathcal P^* = \{\Sigma_J \cap \Sigma^*\}_J$. Its discontinuity set $\partial\mathcal{P}^*$ is the union of the topological boundaries of the atoms $\Sigma_{\{i\}} \cap \Sigma^*$ for inhibitory neurons $i$. It holds the states where at least two neurons reach threshold spontaneously together and at least one of them is inhibitory. A limit cycle is a periodic orbit of $\rho$, that is a periodic firing pattern of the network, that attracts the orbits in its basin.

**Theorem.** With an inhibitory neuron and strong enough interactions, the stable asymptotic dynamics are supported on at most countably many limit cycles attracting all orbits that stay at a positive distance from the discontinuity set $\partial\mathcal{P}^*$ of the adapted partition.

## Expansion

Piecewise contractive maps have asymptotic dynamics supported on periodic orbits generically, hence limit cycles.

## Sources

- E. Catsigeras and P. Guiraud, "Integrate and fire neural networks, piecewise contractive maps and limit cycles", Journal of Mathematical Biology 67 (2012), 609–655, <https://doi.org/10.1007/s00285-012-0560-7>; numbering as in arXiv:1011.1525: Theorem 3.
