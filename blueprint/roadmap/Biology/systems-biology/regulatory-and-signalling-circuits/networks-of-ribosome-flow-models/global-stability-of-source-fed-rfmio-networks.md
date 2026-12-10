# Global stability of source-fed RFMIO networks

This page concerns networks of ribosome flow models with input and output, interconnected by weights that distribute each output among inputs, feedback loops allowed, and driven by an external source. It asks when all occupancies of such a network converge to one steady state, whatever the initial occupancies.

**Building block.** The ribosome flow model with input and output (RFMIO) of length $n$ with rates $\lambda_0, \dots, \lambda_n > 0$ and input $u(t) > 0$ is

$$\dot x_1 = u\lambda_0(1 - x_1) - \lambda_1 x_1 (1 - x_2), \qquad \dot x_i = \lambda_{i-1} x_{i-1}(1 - x_i) - \lambda_i x_i (1 - x_{i+1}) \ (2 \le i \le n-1),$$

$$\dot x_n = \lambda_{n-1} x_{n-1}(1 - x_n) - \lambda_n x_n, \qquad y = \lambda_n x_n,$$

with occupancies $x_i \in [0,1]$; $y$ is the ribosome exit (protein production) rate.

**Network.** Take $m$ RFMIOs, RFMIO $j$ with dimension $n_j$, input $u_j$ and output $y_j$, and a source of rate $y_0 > 0$. With weights $v_{k,j} \in [0,1]$ ($k \in \{0, \dots, m\}$, $j \in \{1, \dots, m+1\}$) set

$$u_j = \sum_{k=0}^m v_{k,j}\, y_k, \qquad y := y_{m+1} = \sum_{j=1}^m v_{j,m+1}\, y_j .$$

The network is **feasible** if every $v_{k,j} \in [0,1]$ and $\sum_{j=1}^{m+1} v_{k,j} = 1$ for each $k$ (each output is distributed, not created). Feedback loops (for example ribosome recycling from an output back to an input) are allowed. Let $z \in [0,1]^\ell$, $\ell = \sum_j n_j$, collect all occupancies, and let $z(t,a)$ denote the network state at time $t \ge 0$ for the initial condition $z(0) = a$. RFMIO $j$ is **reachable from the source along a path of positive weights** if there are indices $0 = k_0, k_1, \dots, k_r = j$ with $v_{k_{s-1},k_s} > 0$ for $s = 1, \dots, r$.

**Theorem.** A feasible network with source rate $y_0 > 0$ in which every RFMIO is reachable from the source along a path of positive weights has a steady state $e \in (0,1)^\ell$ with $\lim_{t\to\infty} z(t,a) = e$ for every initial condition $a \in [0,1]^\ell$. The conclusion persists if $\sum_j v_{k,j} = 1$ is relaxed to $\sum_j v_{k,j} \le 1$.

## Expansion

The source's Theorem 2 reads "A feasible network of m RFMIOs admits a globally asymptotically stable steady-state point $e \in (0,1)^\ell$", for every wiring. That fails when an RFMIO is not reachable from the source: a single one-site RFMIO with $\lambda_0 = \lambda_1 = 2$ that receives nothing from the source and feeds $0.9$ of its output back to its input has the two steady states $0$ and $4/9$, and $z(t,0) \equiv 0$. The theorem therefore adds $y_0 > 0$ and reachability from the source.

Each RFMIO is cooperative and, for a positive input bounded away from $0$, contractive on the unit cube. Interconnecting them through distributing (sum-at-most-one) weights gives a cooperative network, and when $y_0 > 0$ reaches every RFMIO each input stays bounded away from $0$, which is what the contraction argument for a unique globally attracting steady state needs; without it the zero state of an unfed loop survives, as in the counterexample above.

## Sources

- I. Nanikashvili, Y. Zarai, A. Ovseevich, T. Tuller, M. Margaliot, "Networks of ribosome flow models for modeling and analyzing intracellular traffic", Scientific Reports 9 (2019) 1703, Theorem 2, <https://doi.org/10.1038/s41598-018-37864-1>, PMCID: PMC6368613.
