# Positive invariance of the node-level QSD ODE

This page concerns the ordinary differential equation behind the node-level individual-based approximation of the quasi-stationary distribution of the Markovian SIS model on a network. It asks whether this ODE keeps every node's infection probability in $[0,1]$, so that integrating it can produce a feasible steady state.

**Setting.** In the Markovian SIS model on a strongly connected network with $N$ nodes, node $j$ infects a susceptible neighbour $i$ at rate $T_{ij}$, and node $i$ recovers at rate $\gamma_i$. The disease-free state is absorbing, so there is no endemic steady state. Long-lived endemic behaviour is described by the *quasi-stationary distribution* (QSD), the limiting law conditioned on non-extinction. Closing the QSD equations under the assumption that node states are independent gives the following problem. Find feasible $\langle Y\rangle^*\in[0,1]^N$, with $\langle X_i\rangle^*=1-\langle Y_i\rangle^*$, solving

$$0=\sum_jT_{ij}\langle X_i\rangle\langle Y_j\rangle-\gamma_i\langle Y_i\rangle+\frac{\langle Y_i\rangle\sum_j\gamma_j\langle Y_j\rangle\prod_{k\neq j}\langle X_k\rangle}{1-\prod_k\langle X_k\rangle}.$$

Here $\langle Y_i\rangle$ is the probability that node $i$ is infected, and $\langle X_i\rangle=1-\langle Y_i\rangle$ is the probability that node $i$ is susceptible. A vector $\langle Y\rangle$ is *feasible* when $\langle Y_i\rangle\in[0,1]$ and $\langle X_i\rangle=1-\langle Y_i\rangle$ for every node $i$. The last term of the equation is the *conditioning correction*: it re-injects the probability mass lost to extinction, in proportion to current infection. The associated ODE system is

$$\frac{\mathrm{d}\langle Y_i\rangle}{\mathrm{d}t}=\sum_jT_{ij}\langle X_i\rangle\langle Y_j\rangle-\gamma_i\langle Y_i\rangle+\frac{\langle Y_i\rangle\sum_j\gamma_j\langle Y_j\rangle\prod_{k\neq j}\langle X_k\rangle}{1-\prod_k\langle X_k\rangle},\qquad \langle X_i\rangle=1-\langle Y_i\rangle,\quad i=1,\dots,N.$$

A set is *positively invariant* for this ODE when every trajectory that starts in the set stays in it for all later times.

**Lemma.** The associated ODE system, whose right-hand side is the expression above, is positively invariant in $[0,1]^N$, so integrating it to equilibrium gives a feasible solution.

## Sources

- Christopher E. Overton, Robert R. Wilkinson, Adedapo Loyinmi, Joel C. Miller and Kieran J. Sharkey, "Approximating Quasi-Stationary Behaviour in Network-Based SIS Dynamics", *Bulletin of Mathematical Biology* 84 (2022), 4, <https://doi.org/10.1007/s11538-021-00964-7>. Preprint version: arXiv:2208.05901 (2022), Section 3 (QSD), Section 4.1 (individual-based approach) and Appendix A, 'Proof that the individual-based node-level QSD model is invariant on $[0,1]^N$', <https://doi.org/10.48550/arXiv.2208.05901>.
