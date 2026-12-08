# A Z-divisible control gives an equivalent PSDBP

This page asks when a controlled branching process (CBP) has the same law as a population-size-dependent branching process (PSDBP), in the case where the number of reproducing individuals splits into one i.i.d. share per current individual.

**Two models.** A *population-size-dependent branching process* (PSDBP) is a Markov chain on $\mathbb N_0$ with

$$Z_n=\sum_{i=1}^{Z_{n-1}}\xi_{n,i}(Z_{n-1}),$$

where, given $Z_{n-1}=z$, the $\xi_{n,i}(z)$ are i.i.d. copies of an offspring law $\xi(z)$ that depends on the current size. A *controlled branching process* (CBP) is a Markov chain with

$$\widetilde Z_n=\sum_{i=1}^{\widetilde\phi_n(\widetilde Z_{n-1})}\widetilde\xi_{n,i},$$

where a random number $\widetilde\phi_n(z)\stackrel d=\widetilde\phi(z)$ of individuals (the control function) reproduce with a fixed offspring law $\widetilde\xi$, the $\widetilde\xi_{n,i}$ being i.i.d. copies of $\widetilde\xi$, independent of the control. Two processes started from the same $z_0\ge1$ are *equivalent* if they have the same law, which for Markov chains means the same one-step law from every attainable state. A state is *attainable* if the process is in it with positive probability at some time $n\ge0$.

**Divisibility.** Call the control function $\widetilde Z$-divisible if $\widetilde\phi(0)=0$ and, for every attainable $z\ge1$, $\widetilde\phi(z)$ is $z$-divisible: $\widetilde\phi(z)\stackrel d=\sum_{i=1}^z\zeta_i(z)$ for i.i.d. $\zeta_i(z)$. Let $\zeta(z)$ have the law of $\zeta_1(z)$, and let $\widetilde\xi_1,\widetilde\xi_2,\dots$ be i.i.d. copies of $\widetilde\xi$, independent of $\zeta(z)$.

**Proposition.** Let the control function of a CBP be $\widetilde Z$-divisible. Then the CBP is equivalent to a PSDBP, with offspring law $\xi(z)=\sum_{j=1}^{\zeta(z)}\widetilde\xi_j$.

## Expansion

Equivalence reduces to asking whether the one-step law $\sum_{i=1}^{\widetilde\phi(z)}\widetilde\xi_i$ splits into $z$ i.i.d. pieces for every attainable $z$. A $z$-divisible control does this directly, by regrouping the reproducing individuals into $z$ i.i.d. families.

## Sources

- Peter Braunsteins, Sophie Hautphenne and James Kerlidis, "Linking population-size-dependent and controlled branching processes", Stochastic Processes and their Applications 181 (2025), 104556, <https://doi.org/10.1016/j.spa.2024.104556>; numbering as in arXiv:2308.01150: Proposition 3.4.
