# Chang's recent common ancestors and identical ancestors point theorem

This node covers J. T. Chang's theorem (1999) on the ancestry of all living individuals in a random biparental (two-parent) Wright–Fisher pedigree. Consider a discrete-generation population of constant size $n$ in which each individual in generation $t$ chooses its two parents uniformly at random from generation $t - 1$, all choices being independent (so the two choices may fall on the same individual). Define $T_n$ as the number of generations back to the most recent common ancestor (MRCA) of all $n$ present-day individuals, and $U_n$ as the number of generations back to the *identical ancestors point* (IAP): the first generation, counting back, in which every individual is a genealogical ancestor either of *all* $n$ present-day individuals or of *none* of them. Chang proved (Theorems 1 and 2) that as $n \to \infty$,

$$
\frac{T_n}{\log_2 n} \xrightarrow{\mathbb{P}} 1 \qquad \text{and} \qquad \frac{U_n}{\log_2 n} \xrightarrow{\mathbb{P}} 1 + \frac{1}{\log_2(1/(2\rho))} \approx 1.7698,
$$

where $\rho \approx 0.203188$ is the root in $(0, 1)$ of $\rho = e^{-2(1-\rho)}$, the extinction probability of a Galton–Watson branching process with $\mathrm{Poisson}(2)$ offspring. In Chang's notation, $\gamma = 2\rho \approx 0.4064$ is the smaller root of $\gamma e^{-\gamma} = 2e^{-2}$ and $\zeta = -1/\log_2 \gamma \approx 0.7698$, so the limit is $1 + \zeta$ ("about $1.77 \log_2 n$" generations).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formal definition of the diploid two-parent Wright–Fisher pedigree graph of size $n$ and the random stopping times $T_n$ (first common ancestor) and $U_n$ (identical ancestors point).
2. Forward branching-process coupling with $\mathrm{Poisson}(2)$ offspring and proof that $T_n / \log_2 n \to 1$ in probability.
3. Analysis of the backward-growing ancestor sets and of the forward descendant sets, compared with the $\mathrm{Poisson}(2)$ Galton–Watson process, proving $U_n / \log_2 n \to 1 + 1/\log_2(1/(2\rho)) \approx 1.7698$ in probability.

## Sources

- J. T. Chang, "Recent common ancestors of all present-day individuals", *Advances in Applied Probability* 31 (1999), 1002–1026, Theorems 1 and 2, <https://doi.org/10.1239/aap/1029955256>.
