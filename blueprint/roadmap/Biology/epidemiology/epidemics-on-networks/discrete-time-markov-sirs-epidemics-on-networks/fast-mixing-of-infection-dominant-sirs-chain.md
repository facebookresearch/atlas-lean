# Fast mixing of infection-dominant SIRS chain

This page concerns the exact Markov chain of the discrete-time SIRS epidemic on a network with direct immunization, in the case where infection wins over simultaneous vaccination. It asks how fast the chain reaches its disease-free stationary distribution.

**Setting.** Let $G$ be a connected graph on $n$ nodes with adjacency matrix $A$, largest eigenvalue $\lambda_{\max}(A)$ and neighbourhoods $N_i$ (the set of neighbours of node $i$). Each node is in state $\xi_i(t) \in \{0, 1, 2\}$ (susceptible, infected, recovered). Fix probabilities $\beta \in [0,1]$, $\delta \in (0,1]$, $\gamma \in (0,1]$. Here $\beta$ is the infection probability on each link, $\delta$ is the recovery probability and $\gamma$ is the probability that a recovered node returns to susceptible.

**Direct immunization.** Allow a susceptible node to become recovered (vaccinated) with probability $\theta \in [0,1]$ per step, where $\gamma\theta \ne 1$ (if $\gamma = \theta = 1$, disease-free nodes alternate between susceptible and recovered and the chain does not converge, as the source notes). In the *infection-dominant model*, a node that is both infected and vaccinated becomes infected. Given the current configuration $X$, nodes update independently. Let $m_i = |\{j \in N_i : X_j = 1\}|$ be the number of infected neighbours. Then:

- a susceptible node becomes infected with probability $1 - (1-\beta)^{m_i}$, becomes recovered with probability $(1-\beta)^{m_i}\theta$, and otherwise stays susceptible;
- an infected node recovers with probability $\delta$ and otherwise stays infected;
- a recovered node returns to susceptible with probability $\gamma$ and otherwise stays recovered.

**Mixing time.** Write $S$ for the transition matrix of this chain on $\{0,1,2\}^n$. Let $\pi$ be its stationary distribution, under which the nodes are independent, no node is infected, and each node is susceptible with probability $\frac{\gamma}{\gamma+\theta}$ and recovered with probability $\frac{\theta}{\gamma+\theta}$. The mixing time is $t_{\mathrm{mix}}(\epsilon) = \min\{t : \sup_\mu \|\mu S^t - \pi\|_{TV} \le \epsilon\}$. Here $\mu$ ranges over initial distributions, and $\|\mu - \nu\|_{TV} = \frac12\sum_X|\mu_X - \nu_X|$ is the total-variation distance. Mixing in $O(\log n)$ steps means that, for each fixed $\epsilon \in (0,1)$, $t_{\mathrm{mix}}(\epsilon)$ is at most a constant multiple of $\log n$.

**Theorem.** In the infection-dominant model, of the two conditions $\frac{\gamma}{\gamma+\theta}\frac{\beta}{\delta}\lambda_{\max}(A) < 1$ and $\frac{\beta}{\delta}\lambda_{\max}(A) < 1$, only the second is assumed, and the chain mixes in $O(\log n)$ steps under the latter condition.

## Depends on

None.

## Proof depends on

- [Logarithmic mixing time of the SIRS chain](logarithmic-mixing-time-of-the-sirs-chain.md)

## Sources

- Navid Azizan Ruhi and Babak Hassibi, "SIRS Epidemics on Complex Networks: Concurrence of Exact Markov Chain and Approximated Models", arXiv:1503.07576 (2015), Section V.A, Theorem V.2, <https://doi.org/10.48550/arXiv.1503.07576>. Published version: 54th IEEE Conference on Decision and Control (CDC 2015), 2919–2926, <https://doi.org/10.1109/CDC.2015.7402660>; the locator above refers to the arXiv version.
