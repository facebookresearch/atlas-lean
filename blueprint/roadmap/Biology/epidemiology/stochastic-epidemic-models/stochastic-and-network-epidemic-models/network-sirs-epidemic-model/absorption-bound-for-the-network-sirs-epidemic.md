# Absorption bound for the network SIRS epidemic

This page studies the exact Markovian SIRS epidemic without vaccination on a finite network. It asks how fast the probability decays that, at time $t$, the chain is not in the configuration where every node is susceptible. The bound depends on the rates, the network size, the initial state and the graph spectrum.

**Model.** Individuals are the nodes of a connected undirected graph $G$ on $N$ nodes with symmetric adjacency matrix $A=(a_{ij})$ and spectral radius (largest eigenvalue) $\lambda_1(A)$. Each node $i$ is in state $X_i(t)\in\{S,I,R\}$ at time $t\ge 0$. As a continuous-time Markov chain on $\{S,I,R\}^N$, a susceptible node is infected at rate $\beta\sum_ja_{ij}\mathbf 1\{X_j=I\}$, where $\mathbf 1\{E\}$ is the indicator of the event $E$. An infected node recovers at rate $\delta$, a recovered node loses immunity at rate $\gamma$, and (optionally) a susceptible node is vaccinated, moving to $R$, at rate $\sigma\ge 0$. Write $Y(t)=(X_1(t),\dots,X_N(t))$ for the state of the chain, and $(S,\dots,S)$ for the configuration in which every node is susceptible. So $\sum_i\mathbf 1\{X_i(0)\in\{I,R\}\}$ is the number of nodes that are infected or recovered at time $0$. In the matrix $\beta A-\delta I$, $I$ is the $N\times N$ identity matrix. The constant $C=C(A,\beta,\delta,\gamma)$ depends only on $A$, $\beta$, $\delta$ and $\gamma$, not on $t$ or on the initial configuration.

**Proposition.** Take $\sigma=0$. If moreover $-\gamma$ is not an eigenvalue of $\beta A-\delta I$, there is a constant $C=C(A,\beta,\delta,\gamma)>0$ with
$$\mathbb P\big(Y(t)\ne(S,\dots,S)\big)\le C\sqrt{N\sum_i\mathbf 1\{X_i(0)\in\{I,R\}\}}\;e^{\max\{\beta\lambda_1(A)-\delta,\,-\gamma\}\,t}$$
for every initial configuration and all $t\ge 0$.

## Expansion

The temporary immunity class adds the rate $-\gamma$ to the decay of the probability of not being fully susceptible.

## Depends on

None.

## Proof depends on

- [Persistence bound for the network SIRS epidemic](persistence-bound-for-the-network-sirs-epidemic.md)

## Sources

- Stefania Ottaviano and Stefano Bonaccorsi, "Some aspects of the Markovian SIRS epidemic on networks and its mean-field approximation", arXiv:1912.11287 (2019), Section 2 (The Exact Model), paragraph "Time to absorbing state", proposition on the probability of no absorption, <https://doi.org/10.48550/arXiv.1912.11287>.
