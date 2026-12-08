# Mean extinction time of network SIRS epidemics

This page studies the exact Markovian SIRS epidemic without vaccination on a finite network. It asks how long, in expectation, the chain takes to reach a configuration with no infected node. It also asks how this time grows with the network size, and under which condition on the rates and the graph spectrum.

**Model.** Individuals are the nodes of a connected undirected graph $G$ on $N$ nodes with symmetric adjacency matrix $A=(a_{ij})$ and spectral radius (largest eigenvalue) $\lambda_1(A)$. Each node $i$ is in state $X_i(t)\in\{S,I,R\}$. As a continuous-time Markov chain on $\{S,I,R\}^N$, a susceptible node is infected at rate $\beta\sum_ja_{ij}\mathbf 1\{X_j=I\}$, where $\mathbf 1\{E\}$ is the indicator of the event $E$. An infected node recovers at rate $\delta$, a recovered node loses immunity at rate $\gamma$, and (optionally) a susceptible node is vaccinated, moving to $R$, at rate $\sigma\ge 0$. The infection-free set is the set of configurations in which no node is in state $I$. All infection-free configurations form a closed class, which the chain enters in finite time almost surely. Here $\log$ is the natural logarithm. For a sequence of graphs $G_N$ on $N$ nodes, $A_N$ is the adjacency matrix of $G_N$.

**Proposition.** Take $\sigma=0$. Let $\tau^{FS}$ be the hitting time of the infection-free set. If $\beta/\delta<1/\lambda_1(A)$, then
$$\mathbb E\,\tau^{FS}\le\frac{\log N+1}{\delta-\beta\lambda_1(A)} .$$
Hence along a graph sequence with $\delta-\beta\lambda_1(A_N)\ge c>0$ for a constant $c$ (for instance $k$-regular graphs, where $\lambda_1=k$), the infection dies out in time $O(\log N)$ in expectation.

## Expansion

Integrating $\min\{1,Ne^{-(\delta-\beta\lambda_1)t}\}$ and splitting at $t^\ast=\log N/(\delta-\beta\lambda_1)$ gives the mean-time bound. This is the SIRS analogue of the fast die-out bound on the expected extinction time of network SIS epidemics.

## Depends on

- [Fast die-out, expected extinction time](../../sis-extinction-times-on-finite-graphs/lintegral-extinction-time-le.md)

## Proof depends on

- [Persistence bound for the network SIRS epidemic](persistence-bound-for-the-network-sirs-epidemic.md)

## Sources

- Stefania Ottaviano and Stefano Bonaccorsi, "Some aspects of the Markovian SIRS epidemic on networks and its mean-field approximation", arXiv:1912.11287 (2019), Section 2 (The Exact Model), subsection "Time to extinction for the SIRS model", corollary to Prop. finalSet on the mean hitting time of the final set, <https://doi.org/10.48550/arXiv.1912.11287>.
