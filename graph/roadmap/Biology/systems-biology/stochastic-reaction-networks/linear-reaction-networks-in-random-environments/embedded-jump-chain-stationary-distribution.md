# Embedded jump chain stationary distribution

This page concerns a continuous-time Markov chain that is observed only at its jump times. It asks which distribution is stationary for the resulting discrete-time embedded chain, given the stationary distribution and the exit rates of the continuous-time chain.

**Setting.** Let $Z$ be a stationary, irreducible continuous-time Markov chain on a countable set $\mathcal Z$ with generator $\Lambda$ (entry $\Lambda(z',z)$ is the rate from $z$ to $z'$), stationary distribution $\pi$ ($\Lambda\pi = 0$) and exit rates $\Lambda_0(z) = -\Lambda(z,z) = \sum_{z'\ne z}\Lambda(z',z)$. Let $\tau_n$ be the jump times of $Z$. The embedded chain $W_n = Z(\tau_n)$ is the discrete-time chain of the states that $Z$ visits. From $z$ it moves to $z'\ne z$ with probability $\Lambda(z',z)/\Lambda_0(z)$. An unnormalized stationary distribution of $W$ is a non-negative function on $\mathcal Z$ that satisfies the stationarity condition of $W$ but need not sum to one.

**Proposition (embedded chain).** With $\tau_n$ the jump times of $Z$, the embedded chain $W_n = Z(\tau_n)$ has the unnormalized stationary distribution $\tilde\pi(z) = \pi(z)\Lambda_0(z)$.

## Sources

- M. Sinzger-D'Angelo, S. Startceva, H. Koeppl, "Bye bye, linearity, bye: quantification of the mean for linear CRNs in a random environment", Journal of Mathematical Biology (2023), Eqs. (2)–(6), Definitions 1–2, Proposition 1, <https://doi.org/10.1007/s00285-023-01973-x>, PMCID PMC10423146.
