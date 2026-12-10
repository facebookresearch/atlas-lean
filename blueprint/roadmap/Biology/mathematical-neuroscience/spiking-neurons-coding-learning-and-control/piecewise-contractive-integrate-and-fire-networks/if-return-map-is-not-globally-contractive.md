# IF return map is not globally contractive

This page asks a question about networks of leaky integrate-and-fire (IF) neurons with instantaneous pulse coupling. Can their return map on the post-firing Poincaré section contract distances on the whole section, in some norm, with respect to the partition by the set of firing neurons?

**Model.** A network of $n$ identical leaky integrate-and-fire neurons with membrane potentials $V_i$ evolves below threshold $\theta > 0$ by $\dot V_i = -\gamma V_i + K$, with $\gamma > 0$, relaxing towards $\beta = K/\gamma > \theta$. When neurons reach $\theta$, the set $J$ of all neurons that fire (spontaneously or through an avalanche of instantaneous excitations, each neuron firing at most once) is reset to $0$, and every other neuron jumps by $\sum_{j\in J}H_{ji}$; $H_{ji} > 0$ is excitatory and $H_{ji} < 0$ inhibitory. The numbers $H_{ji}$, for $j \neq i$, are the interaction values. Hypotheses: (H1) potentials are bounded below by some $\alpha < 0$; (H2) a neuron receiving simultaneous excitation and inhibition fires if the excitation alone reaches threshold.

**Return map.** The Poincaré section is the set $\Sigma = \{\mathbf V \in [\alpha,\theta]^n : V_j = 0 \text{ for some } j\}$ of states just after a firing. The subthreshold flow is $\phi^t_i(\mathbf V) = (V_i - \beta)e^{-\gamma t} + \beta$, and the next firing time is $\bar t(\mathbf V) = \min_i \inf\{t \ge 0 : \phi^t_i(\mathbf V) \ge \theta\}$. For $\mathbf V \in \Sigma$ let $J(\mathbf V)$ be the set of neurons that fire at time $\bar t(\mathbf V)$. The atoms $\Sigma_J = \{\mathbf V \in \Sigma : J(\mathbf V) = J\}$ form the natural partition $\mathcal P$ of $\Sigma$. The dynamics are equivalent to the piecewise continuous return map $\rho$ on $\Sigma$, defined on each atom $\Sigma_J$ by $\rho_i(\mathbf{V}) = 0$ for $i \in J$ and $\rho_i(\mathbf{V}) = \max\{\alpha, \phi_i^{\bar t(\mathbf{V})}(\mathbf{V}) + \sum_{j\in J}H_{ji}\}$ otherwise.

**Contractive zone.** Let $\|\cdot\|$ be a norm on $\mathbb R^n$. A set $A \subset \Sigma$ is a contractive zone for $\rho$ with respect to a partition of $\Sigma$ if there is a constant $\lambda < 1$ such that $\|\rho(\mathbf V) - \rho(\mathbf W)\| \le \lambda \|\mathbf V - \mathbf W\|$ for all $\mathbf V, \mathbf W \in A$ in the same atom of the partition.

**Theorem.** Under (H1)–(H2) there is an open region of interaction values for which $\Sigma$ is not a contractive zone for $\rho$ with respect to the natural partition, in any norm.

## Expansion

Between firings the subthreshold flow is a contraction towards $\beta$, but resets and instantaneous excitatory avalanches create discontinuities and can expand distances, which is why global contraction fails.

## Sources

- E. Catsigeras and P. Guiraud, "Integrate and fire neural networks, piecewise contractive maps and limit cycles", Journal of Mathematical Biology 67 (2012), 609–655, <https://doi.org/10.1007/s00285-012-0560-7>; numbering as in arXiv:1011.1525: Theorem 1.
