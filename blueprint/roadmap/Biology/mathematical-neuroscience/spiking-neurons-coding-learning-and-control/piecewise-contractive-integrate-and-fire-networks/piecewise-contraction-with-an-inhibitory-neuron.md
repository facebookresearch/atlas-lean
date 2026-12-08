# Piecewise contraction with an inhibitory neuron

This page is about the return map of a pulse-coupled network of leaky integrate-and-fire neurons that has at least one inhibitory neuron and strong interactions. It asks whether some metric and some partition of the Poincaré section make this map piecewise contractive on the whole section.

**Model.** A network of $n$ identical leaky integrate-and-fire neurons with membrane potentials $V_i$ evolves below threshold $\theta > 0$ by $\dot V_i = -\gamma V_i + K$, with $\gamma > 0$, relaxing towards $\beta = K/\gamma > \theta$. When neurons reach $\theta$, the set $J$ of all neurons that fire (spontaneously or through an avalanche of instantaneous excitations, each neuron firing at most once) is reset to $0$, and every other neuron jumps by $\sum_{j\in J}H_{ji}$; $H_{ji} > 0$ is excitatory and $H_{ji} < 0$ inhibitory. Hypotheses: (H1) potentials are bounded below by some $\alpha < 0$; (H2) a neuron receiving simultaneous excitation and inhibition fires if the excitation alone reaches threshold; (H3) $\beta < \beta_+(\alpha) = \tfrac12(\alpha + 2\theta + \sqrt{\alpha^2 + 4\theta^2})$ and $\min_{j\neq i}|H_{ji}| > \epsilon := \tfrac12\big(\sqrt{(\beta-\theta)^2 + 4(\beta-\theta)(\beta-\alpha)} - (\beta-\theta)\big)$, the minimum running over all pairs of distinct neurons; (H4) Dale's principle: each neuron is purely excitatory or purely inhibitory.

**Return map.** The Poincaré section is the set $\Sigma = \{\mathbf V \in [\alpha,\theta]^n : V_j = 0 \text{ for some } j\}$ of states just after a firing. The subthreshold flow is $\phi^t_i(\mathbf V) = (V_i - \beta)e^{-\gamma t} + \beta$, and the next firing time is $\bar t(\mathbf V) = \min_i \inf\{t \ge 0 : \phi^t_i(\mathbf V) \ge \theta\}$. For $\mathbf V \in \Sigma$ let $J(\mathbf V)$ be the set of neurons that fire at time $\bar t(\mathbf V)$, and let $\Sigma_J = \{\mathbf V \in \Sigma : J(\mathbf V) = J\}$. The dynamics are equivalent to the piecewise continuous return map $\rho$ on $\Sigma$, defined on each atom $\Sigma_J$ by $\rho_i(\mathbf{V}) = 0$ for $i \in J$ and $\rho_i(\mathbf{V}) = \max\{\alpha, \phi_i^{\bar t(\mathbf{V})}(\mathbf{V}) + \sum_{j\in J}H_{ji}\}$ otherwise.

**Piecewise contraction.** A partition of $\Sigma$ is a family of pairwise disjoint sets, its atoms, whose union is $\Sigma$. Let $d$ be a metric on $\Sigma$. The map $\rho$ is piecewise contractive with respect to $d$ and a partition if there is a constant $\lambda < 1$ such that $d(\rho(\mathbf V), \rho(\mathbf W)) \le \lambda\, d(\mathbf V, \mathbf W)$ for all $\mathbf V, \mathbf W \in \Sigma$ in the same atom. An adapted metric is a metric on $\Sigma$ built for $\rho$ in place of the metric of the supremum norm $\|\mathbf V\| = \max_i |V_i|$.

**Theorem.** Under (H1)–(H4), if at least one neuron is inhibitory, there is an adapted metric and partition of $\Sigma$ for which $\rho$ is piecewise contractive.

## Expansion

Strong inhibition forces every potential down to the floor $\alpha$ or into a bounded box after finitely many firings, inside which the return map contracts on each continuity piece.

## Sources

- E. Catsigeras and P. Guiraud, "Integrate and fire neural networks, piecewise contractive maps and limit cycles", Journal of Mathematical Biology 67 (2012), 609–655, <https://doi.org/10.1007/s00285-012-0560-7>; numbering as in arXiv:1011.1525: Theorem 2.
