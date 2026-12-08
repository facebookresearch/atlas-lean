# Immigration at zero blocks PSDBP equivalence

This page concerns controlled branching processes (CBPs) whose control lets an extinct population restart from zero, and asks whether such a process can have the same law as a population-size-dependent branching process (PSDBP).

**Two models.** A *population-size-dependent branching process* (PSDBP) is a Markov chain on $\mathbb N_0$ with

$$Z_n=\sum_{i=1}^{Z_{n-1}}\xi_{n,i}(Z_{n-1}),$$

where, given $Z_{n-1}=z$, the $\xi_{n,i}(z)$ are i.i.d. copies of an offspring law $\xi(z)$ that depends on the current size. A *controlled branching process* (CBP) is a Markov chain with

$$\widetilde Z_n=\sum_{i=1}^{\widetilde\phi_n(\widetilde Z_{n-1})}\widetilde\xi_{n,i},$$

where a random number $\widetilde\phi_n(z)\stackrel d=\widetilde\phi(z)$ of individuals (the control function) reproduce with a fixed offspring law $\widetilde\xi$, the $\widetilde\xi_{n,i}$ being i.i.d. copies of $\widetilde\xi$, independent of the control. Below, $\widetilde\xi_1,\widetilde\xi_2,\dots$ are i.i.d. copies of $\widetilde\xi$, independent of $\widetilde\phi(0)$, so $\mathbb P\big(\sum_{i=1}^{\widetilde\phi(0)}\widetilde\xi_i>0\big)$ is the probability that the CBP leaves $0$ in one step. A state is *absorbing* if the chain never leaves it once it is there. Two processes started from the same $z_0\ge1$ are *equivalent* if they have the same law, which for Markov chains means the same one-step law from every attainable state. A state is *attainable* if the process is in it with positive probability at some time $n\ge0$.

**Proposition.** A CBP for which $0$ is attainable and $\mathbb P\big(\sum_{i=1}^{\widetilde\phi(0)}\widetilde\xi_i>0\big)>0$ is never equivalent to a PSDBP, since zero is absorbing for a PSDBP.

## Sources

- Peter Braunsteins, Sophie Hautphenne and James Kerlidis, "Linking population-size-dependent and controlled branching processes", Stochastic Processes and their Applications 181 (2025), 104556, <https://doi.org/10.1016/j.spa.2024.104556>; numbering as in arXiv:2308.01150: Remark 3.2 (the no-immigration result, Section 3).
