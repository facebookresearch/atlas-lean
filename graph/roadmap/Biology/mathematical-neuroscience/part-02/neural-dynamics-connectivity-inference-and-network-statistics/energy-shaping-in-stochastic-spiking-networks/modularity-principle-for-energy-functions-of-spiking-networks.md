# Modularity principle for energy functions of spiking networks

For each set $\mathcal I \subseteq \{1, \dots, L\}$ of auxiliary circuits $C_i$, let $\mathbf x_{\mathcal I}(t) \in \{0,1\}^N$ be the principal state at time $t$ of the network with the circuits in $\mathcal I$, under a probability law $\mu$ on joint network sample paths, and let $p_{\mathcal I} : \{0, 1\}^N \to \mathbb R$ be any real-valued function on principal states for each $\mathcal I$. Principal neuron $k$ has membrane potential

$$u_k(t) = b_k + \sum_{l} w_{kl}\,x_l(t) + \sum_{i \in \mathcal I} u_{k,i}(t),$$

where $u_{k,i}(t)$ is the input from circuit $C_i$; the circuits' connections need not be symmetric. An energy $E$ on $\{0,1\}^N$ satisfies the **neural computability condition** if, $\mu$-almost surely, $u_k(t) = E(x_k = 0, \mathbf x_{\setminus k}(t)) - E(x_k = 1, \mathbf x_{\setminus k}(t))$ for every time $t$ and every principal neuron $k$. The principal energy is

$$E_{\mathcal N}(\mathbf x) = -\sum_k b_k x_k - \tfrac12\sum_{k,l} w_{kl}\,x_k x_l .$$

**Theorem (modularity principle).** Assume that for every $\mathcal I$ and every energy $E$ that satisfies the neural computability condition for the network with the circuits in $\mathcal I$, $p_{\mathcal I}$ is the Boltzmann law $p_{\mathcal I}(\mathbf x) = e^{-E(\mathbf x)} / \sum_{\mathbf y} e^{-E(\mathbf y)}$. Let the principal weights be symmetric, $w_{kl} = w_{lk}$, with $w_{kk} = 0$, and suppose that there are functions $U_i$ of the principal state such that for every set $\mathcal I$, $\mu$-almost surely, for every $i \in \mathcal I$, every time $t$ and every principal neuron $k$,

$$u_{k,i}(t) = U_i(x_k = 0, \mathbf x_{\setminus k}(t)) - U_i(x_k = 1, \mathbf x_{\setminus k}(t)).$$

Then for every $\mathcal I$, $p_{\mathcal I}$ is the Boltzmann law of

$$E_{\mathcal N, \mathcal I}(\mathbf x) = E_{\mathcal N}(\mathbf x) + \sum_{i \in \mathcal I} U_i(\mathbf x).$$

## Remarks

The source's claims beyond the statement above. Jonke, Habenschuss and Maass (2016), Section 2.1: in a sufficiently noisy network, for example one whose neurons fire stochastically as in Equation (1), the network-state distribution converges at an exponential rate, from every initial state, to a single stationary (equilibrium) distribution p(x) over the states of the network (Habenschuss et al., 2013).


## Sources

- Z. Jonke, S. Habenschuss, W. Maass, "Solving constraint satisfaction problems with networks of spiking neurons", Frontiers in Neuroscience 10 (2016) 118, Equations 1–9 and Theorem 1 (Modularity Principle), <https://doi.org/10.3389/fnins.2016.00118>, PMCID PMC4811945.
