# Every PSDBP is a controlled branching process

This page concerns population-size-dependent branching processes (PSDBPs) and controlled branching processes (CBPs), two Markov-chain models of density-regulated populations, and asks whether every PSDBP can be written as a CBP.

**Two models.** A *population-size-dependent branching process* (PSDBP) is a Markov chain on $\mathbb N_0$ with

$$Z_n=\sum_{i=1}^{Z_{n-1}}\xi_{n,i}(Z_{n-1}),$$

where, given $Z_{n-1}=z$, the $\xi_{n,i}(z)$ are i.i.d. copies of an offspring law $\xi(z)$ that depends on the current size. We write $\xi_1(z),\dots,\xi_z(z)$ for $z$ i.i.d. copies of $\xi(z)$. A *controlled branching process* (CBP) is a Markov chain with

$$\widetilde Z_n=\sum_{i=1}^{\widetilde\phi_n(\widetilde Z_{n-1})}\widetilde\xi_{n,i},$$

where a random number $\widetilde\phi_n(z)\stackrel d=\widetilde\phi(z)$ of individuals (the control function) reproduce with a fixed offspring law $\widetilde\xi$, the $\widetilde\xi_{n,i}$ being i.i.d. copies of $\widetilde\xi$, independent of the control. Here $\widetilde\xi\equiv1$ means that every reproducing individual has exactly one offspring. Two processes started from the same $z_0\ge1$ are *equivalent* if they have the same law, which for Markov chains means the same one-step law from every attainable state. A state is *attainable* if the process is in it with positive probability at some time $n\ge0$.

**Proposition.** Every PSDBP is a CBP (take $\widetilde\xi\equiv1$ and $\widetilde\phi(z)=\sum_{i=1}^z\xi_i(z)$).

## Sources

- Peter Braunsteins, Sophie Hautphenne and James Kerlidis, "Linking population-size-dependent and controlled branching processes", Stochastic Processes and their Applications 181 (2025), 104556, <https://doi.org/10.1016/j.spa.2024.104556>; numbering as in arXiv:2308.01150: Lemma 3.1 and the remark it justifies, that all PSDBPs are CBPs.
