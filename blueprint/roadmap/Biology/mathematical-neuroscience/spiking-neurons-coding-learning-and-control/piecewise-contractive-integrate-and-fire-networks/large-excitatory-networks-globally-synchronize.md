# Large excitatory networks globally synchronize

This page is about a pulse-coupled network of leaky integrate-and-fire neurons in which every neuron is excitatory. It asks how many neurons the network needs so that every initial state ends in synchronous firing of the whole network.

**Model.** A network of $n$ identical leaky integrate-and-fire neurons with membrane potentials $V_i$ evolves below threshold $\theta > 0$ by $\dot V_i = -\gamma V_i + K$, with $\gamma > 0$, relaxing towards $\beta = K/\gamma > \theta$. When neurons reach $\theta$, the set $J$ of all neurons that fire (spontaneously or through an avalanche of instantaneous excitations, each neuron firing at most once) is reset to $0$, and every other neuron jumps by $\sum_{j\in J}H_{ji}$; $H_{ji} > 0$ is excitatory and $H_{ji} < 0$ inhibitory. Hypothesis (H1): potentials are bounded below by some $\alpha < 0$. All neurons are excitatory when $\min_{j\neq i}H_{ji} > 0$, the minimum running over all pairs of distinct neurons. For a real $x$, $\lceil x \rceil$ is the smallest integer at least $x$.

**Synchronization.** An orbit is synchronized if $V_i(t) = V_j(t)$ for all neurons $i, j$ and all times $t \ge 0$. The network globally synchronizes if, for every initial state, the orbit becomes synchronized after some time $t_0$.

**Theorem.** Under (H1), if all neurons are excitatory and $n \ge \Big\lceil \frac{\theta}{\min_{j\neq i}H_{ji}} \Big\rceil^2$, the network globally synchronizes (all neurons fire together after a transient of explicit bounded length).

## Expansion

In a large excitatory network the cumulative excitation of any firing is enough to push all neurons over threshold within a bounded number of firings, producing one synchronous avalanche.

## Sources

- E. Catsigeras and P. Guiraud, "Integrate and fire neural networks, piecewise contractive maps and limit cycles", Journal of Mathematical Biology 67 (2012), 609–655, <https://doi.org/10.1007/s00285-012-0560-7>; numbering as in arXiv:1011.1525: Theorem 4.
