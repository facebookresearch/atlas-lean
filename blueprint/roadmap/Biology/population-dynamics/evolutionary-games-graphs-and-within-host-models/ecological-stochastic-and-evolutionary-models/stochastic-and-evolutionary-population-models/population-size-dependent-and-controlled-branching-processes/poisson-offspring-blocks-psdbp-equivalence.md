# Poisson offspring blocks PSDBP equivalence

This page asks whether a controlled branching process (CBP) with Poisson offspring and a binomial control that does not split evenly over the current population can have the same law as some population-size-dependent branching process (PSDBP).

**Two models.** A *population-size-dependent branching process* (PSDBP) is a Markov chain on $\mathbb N_0$ with

$$Z_n=\sum_{i=1}^{Z_{n-1}}\xi_{n,i}(Z_{n-1}),$$

where, given $Z_{n-1}=z$, the $\xi_{n,i}(z)$ are i.i.d. copies of an offspring law $\xi(z)$ that depends on the current size. A *controlled branching process* (CBP) is a Markov chain with

$$\widetilde Z_n=\sum_{i=1}^{\widetilde\phi_n(\widetilde Z_{n-1})}\widetilde\xi_{n,i},$$

where a random number $\widetilde\phi_n(z)\stackrel d=\widetilde\phi(z)$ of individuals (the control function) reproduce with a fixed offspring law $\widetilde\xi$, the $\widetilde\xi_{n,i}$ being i.i.d. copies of $\widetilde\xi$, independent of the control. Two processes started from the same $z_0\ge1$ are *equivalent* if they have the same law, which for Markov chains means the same one-step law from every attainable state. A state is *attainable* if the process is in it with positive probability at some time $n\ge0$.

**Divisibility and laws.** Call the control function $\widetilde Z$-divisible if $\widetilde\phi(0)=0$ and, for every attainable $z\ge1$, $\widetilde\phi(z)$ is $z$-divisible: $\widetilde\phi(z)\stackrel d=\sum_{i=1}^z\zeta_i(z)$ for i.i.d. $\zeta_i(z)$. Here $\psi:\mathbb N_0\to\mathbb N_0$ and $p:\mathbb N_0\to(0,1)$ are deterministic functions, $\mathrm{Bin}(\psi(z),p(z))$ is the number of successes in $\psi(z)$ independent trials with success probability $p(z)$, and $\mathrm{Poi}(\lambda)$ is the Poisson law with mean $\lambda>0$.

**Proposition.** Infinite divisibility of the offspring law does not rescue a non-divisible control: with $\widetilde\phi(z)\sim\mathrm{Bin}(\psi(z),p(z))$, $p(z)\in(0,1)$, $\psi(z)\ge1$ for $z\ge1$, a non-$\widetilde Z$-divisible control and Poisson offspring $\widetilde\xi\sim\mathrm{Poi}(\lambda)$, no equivalent PSDBP exists.

## Expansion

The Poisson-offspring obstruction rests on the fact that a mixture of Poisson laws over a non-degenerate bounded mixing law is not infinitely divisible.

## Sources

- Peter Braunsteins, Sophie Hautphenne and James Kerlidis, "Linking population-size-dependent and controlled branching processes", Stochastic Processes and their Applications 181 (2025), 104556, <https://doi.org/10.1016/j.spa.2024.104556>; numbering as in arXiv:2308.01150: Proposition 3.7.
