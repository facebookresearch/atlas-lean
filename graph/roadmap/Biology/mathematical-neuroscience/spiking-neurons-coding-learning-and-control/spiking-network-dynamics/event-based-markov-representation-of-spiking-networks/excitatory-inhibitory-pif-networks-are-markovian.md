# Excitatory–inhibitory PIF networks are Markovian

This page asks whether the Markovian, event-based description of the spike times of noisy perfect integrate-and-fire networks extends beyond purely inhibitory connections. It considers networks that also contain excitatory connections, where an incoming spike can bring a neuron's next spike forward.

**Perfect integrate-and-fire network.** Each neuron $i = 1, \dots, N$ has membrane potential $V^{(i)}$, which obeys $\tau_i\,dV^{(i)} = I_e^{(i)}(t)\,dt + \sigma_i\,dW^{(i)}_t$ between spikes. Here $\tau_i > 0$ is a time constant, $I_e^{(i)}$ is the external input current, $\sigma_i > 0$ is the noise intensity, and $W^{(1)}, \dots, W^{(N)}$ are independent standard Brownian motions. Neuron $i$ fires when $V^{(i)}$ reaches the threshold $\theta$. Its potential is then reset to $V_r^{(i)}$, and every neuron $j$ receiving the spike jumps $V^{(j)} \mapsto V^{(j)} + w_{ij}$, where $w_{ij}$ is the synaptic weight from $i$ to $j$. A connection is *excitatory* when $w_{ij} > 0$ and *inhibitory* when $w_{ij} < 0$.

**Markovian event-based description.** Let $X^{(i)}(t) \ge 0$ be the time remaining until neuron $i$ would next fire if it received no spike in the meantime, and let $X_n$ be the vector of these countdowns just after the $n$-th spike time $t_n$. A *Markovian event-based description* of the network is a Markov chain, built from the countdowns $X_n$ at the spike times $t_n$ and possibly additional variables, whose transitions don't refer to the membrane potential process and whose spike times are equal in law to those of the network.

**Proposition.** Beyond purely inhibitory networks, a network of perfect integrate-and-fire neurons with both excitatory and inhibitory connections also has a Markovian event-based description.

## Sources

- Jonathan D. Touboul and Olivier D. Faugeras, "A Markovian event-based framework for stochastic spiking neural networks", *Journal of Computational Neuroscience* 31 (2011), 485–507, <https://doi.org/10.1007/s10827-011-0327-y>. Preprint version: arXiv:0911.3462 (2009), Section 1 (definition of the countdown process), Proposition 3.1 (Section 3), <https://doi.org/10.48550/arXiv.0911.3462>.
