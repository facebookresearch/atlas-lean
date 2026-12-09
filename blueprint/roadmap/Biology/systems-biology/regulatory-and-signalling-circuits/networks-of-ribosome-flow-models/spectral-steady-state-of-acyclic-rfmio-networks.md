# Spectral steady state of acyclic RFMIO networks

This page concerns feed-forward networks of ribosome flow models with input and output, in which no RFMIO's input depends directly or indirectly on its own output. It asks how the network steady state can be obtained without simulating the dynamics, from the eigenvalue description of a single ribosome flow model.

**Building block.** The ribosome flow model with input and output (RFMIO) of length $n$ with rates $\lambda_0, \dots, \lambda_n > 0$ and input $u(t) > 0$ is

$$\dot x_1 = u\lambda_0(1 - x_1) - \lambda_1 x_1 (1 - x_2), \qquad \dot x_i = \lambda_{i-1} x_{i-1}(1 - x_i) - \lambda_i x_i (1 - x_{i+1}) \ (2 \le i \le n-1),$$

$$\dot x_n = \lambda_{n-1} x_{n-1}(1 - x_n) - \lambda_n x_n, \qquad y = \lambda_n x_n,$$

with occupancies $x_i \in [0,1]$; $y$ is the ribosome exit (protein production) rate. For constant $u \equiv c$ it is an RFM with initiation rate $c\lambda_0$, whose steady state (the limit $e = (e_1, \dots, e_n)$ of the occupancies and the limit $y_{ss}$ of the output) is given spectrally, by the **spectral formula**: if $\sigma > 0$ and $\zeta > 0$ are the Perron eigenvalue and eigenvector of the symmetric tridiagonal $(n+2)\times(n+2)$ matrix with zero diagonal and off-diagonal entries $(c\lambda_0)^{-1/2}, \lambda_1^{-1/2}, \dots, \lambda_n^{-1/2}$, then $y_{ss} = \sigma^{-2}$ and $e_i = \lambda_i^{-1/2}\sigma^{-1}\zeta_{i+2}/\zeta_{i+1}$.

**Network.** Take $m$ RFMIOs, RFMIO $j$ with dimension $n_j$, input $u_j$ and output $y_j$, and a source of rate $y_0 > 0$. With weights $v_{k,j} \in [0,1]$ ($k \in \{0, \dots, m\}$, $j \in \{1, \dots, m+1\}$) set

$$u_j = \sum_{k=0}^m v_{k,j}\, y_k, \qquad y := y_{m+1} = \sum_{j=1}^m v_{j,m+1}\, y_j .$$

The network is **feasible** if every $v_{k,j} \in [0,1]$ and $\sum_{j=1}^{m+1} v_{k,j} = 1$ for each $k$ (each output is distributed, not created). The **connection graph** has the source and the RFMIOs as nodes and an edge from $k$ to $j$ whenever $v_{k,j} > 0$; it is acyclic when no input $u_j$ depends directly or indirectly on the output $y_j$. A **downstream** RFMIO is one fed by outputs of other RFMIOs. For RFMIO $j$, $u_{ss}$ denotes the steady-state value $\lim_{t\to\infty} u_j(t) = \sum_k v_{k,j}\, y_{k,ss}$ of its input, where $y_{k,ss} = \lim_{t\to\infty} y_k(t)$ and $y_{0,ss} = y_0$.

**Theorem.** If the connection graph of a feasible network is acyclic, the steady state can be computed RFMIO by RFMIO from the spectral formula, each downstream RFMIO seeing the constant input $u_{ss}$.

## Expansion

Each RFMIO is cooperative and, for a positive input bounded away from $0$, contractive on the unit cube; along a feed-forward cascade each output becomes the next RFMIO's initiation factor. The source states that the steady-state network output $y_{ss}$ is then strictly concave in the weights; this fails already for two one-site RFMIOs in a feed-forward network, and holds for one split of a constant source among RFMIOs that feed the output directly.

## Sources

- I. Nanikashvili, Y. Zarai, A. Ovseevich, T. Tuller, M. Margaliot, "Networks of ribosome flow models for modeling and analyzing intracellular traffic", Scientific Reports 9 (2019) 1703, Theorem 1 and section "Spectral Representation of the Network Steady-State" (with Example 6), <https://doi.org/10.1038/s41598-018-37864-1>, PMCID: PMC6368613.
