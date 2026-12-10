# Synchronization in the contractive zone

This page is about a pulse-coupled network of leaky integrate-and-fire neurons in which every neuron is excitatory, with strong interactions. It asks what happens to an orbit of the return map once it enters the region $\Sigma^*$ of the Poincaré section, for a network of any size.

**Model.** A network of $n$ identical leaky integrate-and-fire neurons with membrane potentials $V_i$ evolves below threshold $\theta > 0$ by $\dot V_i = -\gamma V_i + K$, with $\gamma > 0$, relaxing towards $\beta = K/\gamma > \theta$. When neurons reach $\theta$, the set $J$ of all neurons that fire (spontaneously or through an avalanche of instantaneous excitations, each neuron firing at most once) is reset to $0$, and every other neuron jumps by $\sum_{j\in J}H_{ji}$; $H_{ji} > 0$ is excitatory and $H_{ji} < 0$ inhibitory. A network is purely excitatory when $H_{ji} > 0$ for all $j \neq i$. Hypotheses: (H1) potentials are bounded below by some $\alpha < 0$; (H3) $\beta < \beta_+(\alpha) = \tfrac12(\alpha + 2\theta + \sqrt{\alpha^2 + 4\theta^2})$ and $\min_{j\neq i}|H_{ji}| > \epsilon := \tfrac12\big(\sqrt{(\beta-\theta)^2 + 4(\beta-\theta)(\beta-\alpha)} - (\beta-\theta)\big)$.

**Return map.** The Poincaré section is the set $\Sigma = \{\mathbf V \in [\alpha,\theta]^n : V_j = 0 \text{ for some } j\}$ of states just after a firing. The subthreshold flow is $\phi^t_i(\mathbf V) = (V_i - \beta)e^{-\gamma t} + \beta$, and the next firing time is $\bar t(\mathbf V) = \min_i \inf\{t \ge 0 : \phi^t_i(\mathbf V) \ge \theta\}$. For $\mathbf V \in \Sigma$ let $J(\mathbf V)$ be the set of neurons that fire at time $\bar t(\mathbf V)$. The return map $\rho$ on $\Sigma$ is given by $\rho_i(\mathbf{V}) = 0$ for $i \in J(\mathbf V)$ and $\rho_i(\mathbf{V}) = \max\{\alpha, \phi_i^{\bar t(\mathbf{V})}(\mathbf{V}) + \sum_{j\in J(\mathbf V)}H_{ji}\}$ otherwise.

**The zone $\Sigma^*$.** For $c \in [0,\theta]$ let $\mathcal{C}_c = \{\mathbf V \in \Sigma : \alpha \le V_i \le c \text{ for all } i\}$. Let $\bar c = \beta - \tfrac12\big(\beta - \theta + \sqrt{(\beta-\theta)^2 + 4(\beta-\theta)(\beta-\alpha)}\big) = \theta - \epsilon$, which is positive under (H3). Let $\Sigma^* = \overline{\rho(\mathcal{C}_{\bar c})}$, the closure of the image of $\mathcal C_{\bar c}$. The network synchronizes when, from some time on, all potentials are equal, so all neurons fire together.

**Proposition.** Under (H1) and (H3), a purely excitatory network whose orbit enters $\Sigma^*$ synchronizes regardless of its size.

## Sources

- E. Catsigeras and P. Guiraud, "Integrate and fire neural networks, piecewise contractive maps and limit cycles", Journal of Mathematical Biology 67 (2012), 609–655, <https://doi.org/10.1007/s00285-012-0560-7>; numbering as in arXiv:1011.1525: Proposition 4.2.
