# PSDBP equivalence for binomial control

This page asks when a controlled branching process (CBP) whose control function is binomial has the same law as some population-size-dependent branching process (PSDBP).

**Two models.** A *population-size-dependent branching process* (PSDBP) is a Markov chain on $\mathbb N_0$ with

$$Z_n=\sum_{i=1}^{Z_{n-1}}\xi_{n,i}(Z_{n-1}),$$

where, given $Z_{n-1}=z$, the $\xi_{n,i}(z)$ are i.i.d. copies of an offspring law $\xi(z)$ that depends on the current size. A *controlled branching process* (CBP) is a Markov chain with

$$\widetilde Z_n=\sum_{i=1}^{\widetilde\phi_n(\widetilde Z_{n-1})}\widetilde\xi_{n,i},$$

where a random number $\widetilde\phi_n(z)\stackrel d=\widetilde\phi(z)$ of individuals (the control function) reproduce with a fixed offspring law $\widetilde\xi$, the $\widetilde\xi_{n,i}$ being i.i.d. copies of $\widetilde\xi$, independent of the control. Two processes started from the same $z_0\ge1$ are *equivalent* if they have the same law, which for Markov chains means the same one-step law from every attainable state. A state is *attainable* if the process is in it with positive probability at some time $n\ge0$.

**Control.** For a deterministic function $\psi:\mathbb N_0\to\mathbb N_0$ and $q\in[0,1]$, *binomial control* means that $\widetilde\phi(z)$ has the binomial law $\mathrm{Bin}(\psi(z),q)$, the number of successes in $\psi(z)$ independent trials with success probability $q$.

**Proposition.** With binomial control $\widetilde\phi(z)\sim\mathrm{Bin}(\psi(z),q)$, $\psi(0)=0$ and $\psi(z)/z\in\mathbb N_0$ for all attainable $z\ge1$ suffice for the CBP to be equivalent to a PSDBP.

## Sources

- Peter Braunsteins, Sophie Hautphenne and James Kerlidis, "Linking population-size-dependent and controlled branching processes", Stochastic Processes and their Applications 181 (2025), 104556, <https://doi.org/10.1016/j.spa.2024.104556>; numbering as in arXiv:2308.01150: Corollary 3.6.
