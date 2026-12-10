# Dominance turnover in the Liggett–Schinazi model

This page is about the Liggett–Schinazi birth–death model of pathogen types that carry random fitness values. It asks how likely it is that the type that dominates at an earlier time $\delta t$ still dominates at a later time $t$ when $t$ is large, and how the answer depends on the birth-rate parameter $\lambda$.

**Model (Liggett–Schinazi).** Fix $\lambda > 0$. The number of pathogen types alive is a birth–death chain $N(t)$ in continuous time $t \ge 0$ with birth rate $\lambda N$ and death rate $N$. Each new type receives an independent fitness value, a death removes the type with the lowest fitness, and the type with the highest fitness is **dominating**. When only one type is alive it cannot die, so state $1$ reflects. Only fitness ranks matter, so the fitness distribution is irrelevant. Below, $\Pr$ denotes probability.

**Theorem.** For $\delta\in(0,1)$, as $t\to\infty$,
$$\Pr(\text{the dominating types at times } \delta t \text{ and } t \text{ coincide}) \to \begin{cases}\delta, & \lambda \le 1,\\ 0, & \lambda > 1.\end{cases}$$

In the subcritical and critical regime one type can dominate for long periods, the influenza-like pattern. In the supercritical regime the dominating type keeps changing, the HIV-like pattern.

## Sources

- K. Bartoszek, "Simulating an infinite mean waiting time", arXiv:1907.10117 (2019), Section 1, Theorem 1.1, <https://doi.org/10.48550/arXiv.1907.10117>.
- T. M. Liggett and R. B. Schinazi, "A stochastic model for phylogenetic trees", J. Appl. Probab. (2009), Theorem 1.
