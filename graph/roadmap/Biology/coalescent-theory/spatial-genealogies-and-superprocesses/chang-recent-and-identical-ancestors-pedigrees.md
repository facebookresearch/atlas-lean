# Chang's recent common ancestors and identical ancestors point theorem

This node covers J. T. Chang's theorem (1999) on the ancestry of all living individuals in a random bisexual (diploid) Wright–Fisher pedigree. Consider a discrete-generation population of constant size $n$ in which each individual in generation $t$ independently chooses two parents uniformly at random (with or without replacement) from generation $t - 1$. Define $T_n$ as the number of generations back to the most recent common ancestor (MRCA) of all $n$ present-day individuals, and $U_n$ as the number of generations back to the *identical ancestors point* (IAP), beyond which every individual in generation $U_n$ is either a genealogical ancestor of *all* $n$ present-day individuals or of *none* of them. Chang proved that as $n \to \infty$,

$$
\frac{T_n}{\log_2 n} \xrightarrow{\mathbb{P}} 1 \qquad \text{and} \qquad \frac{U_n}{\log_2 n} \xrightarrow{\mathbb{P}} \gamma \approx 1.7690,
$$

where $\gamma = 1 + \frac{1}{\log_2(1/\rho)} \approx 1.7690$ and $\rho \approx 0.20319$ is the extinction probability of a Galton–Watson branching process with $\mathrm{Poisson}(2)$ offspring (satisfying $e^{-2(1-\rho)} = \rho$).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formal definition of the diploid two-parent Wright–Fisher pedigree graph of size $n$ and the random stopping times $T_n$ (first common ancestor) and $U_n$ (identical ancestors point).
2. Forward branching-process coupling with $\mathrm{Poisson}(2)$ offspring and proof that $T_n / \log_2 n \to 1$ in probability.
3. Analysis of the backward-growing and forward-surviving ancestor sets, proving $U_n / \log_2 n \to 1 + (\log_2(1/\rho))^{-1} \approx 1.7690$ in probability, and showing that at $U_n$ the fraction of universal ancestors converges to $1 - \rho \approx 0.7968$.

## Sources

- J. T. Chang, "Recent common ancestors of all present-day individuals", *Advances in Applied Probability* 31 (1999), 1002–1026.
