# Forward invariance of the contractive zone

This page is about the return map of a pulse-coupled network of leaky integrate-and-fire neurons with strong interactions. It looks at a set $\Sigma^*$ of states with low potentials in the Poincaré section. It asks whether the map contracts distances on this set and whether orbits that enter the set stay in it.

**Model.** A network of $n$ identical leaky integrate-and-fire neurons with membrane potentials $V_i$ evolves below threshold $\theta > 0$ by $\dot V_i = -\gamma V_i + K$, with $\gamma > 0$, relaxing towards $\beta = K/\gamma > \theta$. When neurons reach $\theta$, the set $J$ of all neurons that fire (spontaneously or through an avalanche of instantaneous excitations, each neuron firing at most once) is reset to $0$, and every other neuron jumps by $\sum_{j\in J}H_{ji}$; $H_{ji} > 0$ is excitatory and $H_{ji} < 0$ inhibitory. Hypotheses: (H1) potentials are bounded below by some $\alpha < 0$; (H2) a neuron receiving simultaneous excitation and inhibition fires if the excitation alone reaches threshold; (H3) $\beta < \beta_+(\alpha) = \tfrac12(\alpha + 2\theta + \sqrt{\alpha^2 + 4\theta^2})$ and $\min_{j\neq i}|H_{ji}| > \epsilon := \tfrac12\big(\sqrt{(\beta-\theta)^2 + 4(\beta-\theta)(\beta-\alpha)} - (\beta-\theta)\big)$, the minimum running over all pairs of distinct neurons; (H4) Dale's principle: each neuron is purely excitatory or purely inhibitory.

**Return map.** The Poincaré section is the set $\Sigma = \{\mathbf V \in [\alpha,\theta]^n : V_j = 0 \text{ for some } j\}$ of states just after a firing. The subthreshold flow is $\phi^t_i(\mathbf V) = (V_i - \beta)e^{-\gamma t} + \beta$, and the next firing time is $\bar t(\mathbf V) = \min_i \inf\{t \ge 0 : \phi^t_i(\mathbf V) \ge \theta\}$. For $\mathbf V \in \Sigma$ let $J(\mathbf V)$ be the set of neurons that fire at time $\bar t(\mathbf V)$. The atoms $\Sigma_J = \{\mathbf V \in \Sigma : J(\mathbf V) = J\}$ form the natural partition $\mathcal P$ of $\Sigma$. The dynamics are equivalent to the piecewise continuous return map $\rho$ on $\Sigma$, defined on each atom $\Sigma_J$ by $\rho_i(\mathbf{V}) = 0$ for $i \in J$ and $\rho_i(\mathbf{V}) = \max\{\alpha, \phi_i^{\bar t(\mathbf{V})}(\mathbf{V}) + \sum_{j\in J}H_{ji}\}$ otherwise.

**Contractive zone.** Let $\|\mathbf V\| = \max_i |V_i|$ be the supremum norm. A set $A \subset \Sigma$ is a contractive zone for $\rho$ with respect to $\mathcal P$ if there is a constant $\lambda < 1$ such that $\|\rho(\mathbf V) - \rho(\mathbf W)\| \le \lambda \|\mathbf V - \mathbf W\|$ for all $\mathbf V, \mathbf W \in A$ in the same atom of $\mathcal P$. A set $A$ is forward invariant if $\rho(A) \subset A$, so an orbit that enters $A$ stays in $A$.

**The set $\Sigma^*$.** For $c \in [0,\theta]$ let $\mathcal{C}_c = \{\mathbf V \in \Sigma : \alpha \le V_i \le c \text{ for all } i\}$. Let $\bar c = \beta - \tfrac12\big(\beta - \theta + \sqrt{(\beta-\theta)^2 + 4(\beta-\theta)(\beta-\alpha)}\big) = \theta - \epsilon$, which is positive under (H3). Let $\Sigma^* = \overline{\rho(\mathcal{C}_{\bar c})}$, the closure of the image of $\mathcal C_{\bar c}$ under $\rho$.

**Proposition.** Under (H1)–(H4), the set $\Sigma^*$ is a forward-invariant contractive zone.

## Expansion

Inside the bounded box of low potentials the return map contracts on each continuity piece.

## Sources

- E. Catsigeras and P. Guiraud, "Integrate and fire neural networks, piecewise contractive maps and limit cycles", Journal of Mathematical Biology 67 (2012), 609–655, <https://doi.org/10.1007/s00285-012-0560-7>; numbering as in arXiv:1011.1525: Proposition 3.8.
