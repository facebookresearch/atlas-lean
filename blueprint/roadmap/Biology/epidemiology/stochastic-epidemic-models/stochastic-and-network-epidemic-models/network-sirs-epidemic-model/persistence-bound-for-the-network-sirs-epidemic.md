# Persistence bound for the network SIRS epidemic

This page studies the exact Markovian SIRS epidemic without vaccination on a finite network. It asks how fast the probability that at least one node is still infected at time $t$ decays. The answer is given in terms of the infection and recovery rates, the network size, the initial infection and the spectral radius of the graph.

**Model.** Individuals are the nodes of a connected undirected graph $G$ on $N$ nodes with symmetric adjacency matrix $A=(a_{ij})$ and spectral radius (largest eigenvalue) $\lambda_1(A)$. Each node $i$ is in state $X_i(t)\in\{S,I,R\}$. As a continuous-time Markov chain on $\{S,I,R\}^N$, a susceptible node is infected at rate $\beta\sum_ja_{ij}\mathbf 1\{X_j=I\}$, an infected node recovers at rate $\delta$, a recovered node loses immunity at rate $\gamma$, and (optionally) a susceptible node is vaccinated, moving to $R$, at rate $\sigma\ge 0$. Here $\mathbf 1\{E\}$ is the indicator of the event $E$, so $\sum_i\mathbf 1\{X_i(t)=I\}$ is the number of infected nodes at time $t$.

**Proposition.** With $\sigma=0$, for every initial configuration and all $t\ge 0$,
$$\mathbb P\Big(\sum_i\mathbf 1\{X_i(t)=I\}>0\Big)\le\sqrt{N\sum_i\mathbf 1\{X_i(0)=I\}}\;e^{(\beta\lambda_1(A)-\delta)t}.$$

## Expansion

The marginal infection probabilities $P_i(t)=\mathbb P(X_i(t)=I)$ satisfy an exact equation whose pair-correlation terms enter with a minus sign, so $\dot P\le(\beta A-\delta I)P$ componentwise. Here $I$ is the $N\times N$ identity matrix. Since $\beta A-\delta I$ is Metzler, $P(t)\le e^{t(\beta A-\delta I)}P(0)$. A union bound gives $\mathbb P(\text{some }I)\le\mathbf 1^{\mathsf T}P(t)$, and Cauchy–Schwarz with symmetric $A$ gives the $\sqrt N\,\|P(0)\|_2$ factor.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stefania Ottaviano and Stefano Bonaccorsi, "Some aspects of the Markovian SIRS epidemic on networks and its mean-field approximation", arXiv:1912.11287 (2019), Section 2 (The Exact Model), subsection "Time to extinction for the SIRS model", proposition bounding the persistence probability (Prop. finalSet), <https://doi.org/10.48550/arXiv.1912.11287>.
