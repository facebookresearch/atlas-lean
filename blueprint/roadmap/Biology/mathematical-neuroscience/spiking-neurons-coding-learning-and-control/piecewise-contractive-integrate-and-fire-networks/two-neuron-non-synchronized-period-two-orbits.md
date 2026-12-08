# Two-neuron non-synchronized period-two orbits

This page is about the smallest excitatory network: two leaky integrate-and-fire neurons that excite each other with the same weight. It asks whether such a network must synchronize, or whether it can keep firing out of step, which bears on whether global synchronization of excitatory networks needs a condition on their size.

**Model.** A network of $n$ identical leaky integrate-and-fire neurons with membrane potentials $V_i$ evolves below threshold $\theta > 0$ by $\dot V_i = -\gamma V_i + K$, with $\gamma > 0$, relaxing towards $\beta = K/\gamma > \theta$. When neurons reach $\theta$, the set $J$ of all neurons that fire (spontaneously or through an avalanche of instantaneous excitations, each neuron firing at most once) is reset to $0$, and every other neuron jumps by $\sum_{j\in J}H_{ji}$; $H_{ji} > 0$ is excitatory and $H_{ji} < 0$ inhibitory. Here $n = 2$, and $H_{12}$ and $H_{21}$ are the jumps that each neuron's firing causes in the other.

**Return map.** The Poincaré section is the set $\Sigma$ of states just after a firing, in which some potential equals $0$. The return map $\rho$ sends a state of $\Sigma$ to the state just after the next firing. A period-two orbit is the orbit of a state $\mathbf V$ with $\rho^2(\mathbf V) = \mathbf V$ and $\rho(\mathbf V) \neq \mathbf V$. An orbit is non-synchronized when the two potentials are not equal along it, so the two neurons do not fire together.

**Proposition.** For two neurons with $H_{12} = H_{21} \in (0,\theta)$ there are non-synchronized period-two orbits, so a size condition is needed.

## Sources

- E. Catsigeras and P. Guiraud, "Integrate and fire neural networks, piecewise contractive maps and limit cycles", Journal of Mathematical Biology 67 (2012), 609–655, <https://doi.org/10.1007/s00285-012-0560-7>; numbering as in arXiv:1011.1525: Proposition 4.3.
