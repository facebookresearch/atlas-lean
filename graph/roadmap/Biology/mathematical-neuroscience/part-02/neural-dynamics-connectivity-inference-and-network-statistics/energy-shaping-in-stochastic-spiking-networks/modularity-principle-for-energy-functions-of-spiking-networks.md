# Modularity principle for energy functions of spiking networks

For each set $\mathcal I \subseteq \{1, \dots, L\}$ of auxiliary circuits $C_i$, let $\mathbf x_{\mathcal I}(t) \in \{0,1\}^N$ be the principal state at time $t$ of the network with the circuits in $\mathcal I$, a measurable function of the sample path under a probability law $\mu$ on joint network sample paths, and let $p_{\mathcal I}$ be its stationary law: $p_{\mathcal I}(\mathbf y) = \mu(\mathbf x_{\mathcal I}(t) = \mathbf y)$ for every time $t$ and every state $\mathbf y$. Principal neuron $k$ has membrane potential

$$u_k(t) = b_k + \sum_{l} w_{kl}\,x_l(t) + \sum_{i \in \mathcal I} u_{k,i}(t),$$

where $u_{k,i}(t)$ is the input from circuit $C_i$; the circuits' connections need not be symmetric. An energy $E$ on $\{0,1\}^N$ satisfies the **neural computability condition** if, $\mu$-almost surely, $u_k(t) = E(x_k = 0, \mathbf x_{\setminus k}(t)) - E(x_k = 1, \mathbf x_{\setminus k}(t))$ for every time $t$ and every principal neuron $k$. The principal energy is

$$E_{\mathcal N}(\mathbf x) = -\sum_k b_k x_k - \tfrac12\sum_{k,l} w_{kl}\,x_k x_l .$$

**Theorem (modularity principle).** Assume that for every $\mathcal I$ and every energy $E$ that satisfies the neural computability condition for the network with the circuits in $\mathcal I$, the stationary law $p_{\mathcal I}$ is the Boltzmann law $p_{\mathcal I}(\mathbf x) = e^{-E(\mathbf x)} / \sum_{\mathbf y} e^{-E(\mathbf y)}$. Let the principal weights be symmetric, $w_{kl} = w_{lk}$, with $w_{kk} = 0$, and suppose that there are functions $U_i$ of the principal state such that for every set $\mathcal I$, $\mu$-almost surely, for every $i \in \mathcal I$, every time $t$ and every principal neuron $k$,

$$u_{k,i}(t) = U_i(x_k = 0, \mathbf x_{\setminus k}(t)) - U_i(x_k = 1, \mathbf x_{\setminus k}(t)).$$

Then for every $\mathcal I$, $p_{\mathcal I}$ is the Boltzmann law of

$$E_{\mathcal N, \mathcal I}(\mathbf x) = E_{\mathcal N}(\mathbf x) + \sum_{i \in \mathcal I} U_i(\mathbf x).$$

## Remarks

The source's claims beyond the statement above. Jonke, Habenschuss and Maass (2016), Section 2.1: "If there is a sufficient amount of noise in the network, caused for example by the stochastic firing of neurons according to Equation (1), the distribution of these network states converges exponentially fast from any initial state to a unique stationary (equilibrium) distribution p(x) of network states (Habenschuss et al., 2013)."

## Expansion

Membrane integration is linear, so the contributions of the principal weights and of each circuit add; under the hypothesis, the total potential of each principal neuron equals the energy difference of $E_{\mathcal N} + \sum_{i \in \mathcal I} U_i$ for flipping that neuron, which is exactly the neural computability condition for that energy. Auxiliary neurons may relate stochastically to principal neurons, avoiding the large energy barriers that arise when higher-order terms are built from deterministically defined, symmetrically connected hidden units. Examples are a winner-take-all motif, which raises the energy of states in which not exactly one of $K$ principal neurons is active (encoding a $K$-valued variable), and an OR motif with one excitatory and one inhibitory auxiliary neuron that penalizes states with none of its principal neurons active, which together encode traveling-salesman and 3-SAT instances as energy landscapes searched by the network's stochastic dynamics.

Statement prerequisites:

- [The Boltzmann distribution is canonical](../../../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/is-canonical-boltzmann-prob.md)

## Sources

- Z. Jonke, S. Habenschuss, W. Maass, "Solving constraint satisfaction problems with networks of spiking neurons", Frontiers in Neuroscience 10 (2016) 118, Equations 1–9 and Theorem 1 (Modularity Principle), <https://doi.org/10.3389/fnins.2016.00118>, PMCID PMC4811945.
