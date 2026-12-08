# Age given the phase under Poisson births

Individuals are born at the epochs of a Poisson process and have a phase-type lifetime. One individual alive at time $0$ is sampled and found in a given phase. This page asks what the distribution of its age is.

Model an individual's life as a continuous-time Markov chain on transient phases $\{1,\dots,m\}$ and one absorbing state $0$ (death). Let $\mathbf{Q}$ be the $m \times m$ sub-generator on the transient phases (nonsingular, so $(-\mathbf{Q})^{-1} \ge 0$ exists), $\boldsymbol\alpha$ the initial phase distribution at birth (a $1 \times m$ row vector), and $\mathbf{e}_j$ the $j$-th unit column vector. The lifetime $L$ is phase-type $\mathrm{PH}(\boldsymbol\alpha,\mathbf{Q})$. $e^{\mathbf{Q}s}$ is the matrix exponential of $\mathbf{Q}s$.

**Lemma.** If births occur at the epochs of a Poisson process on $(-\infty,0)$ and an individual is sampled at time $0$ and found in phase $j$, its age $A$ satisfies

$$
F_j(s) := \mathbb{P}[A \le s \mid \text{phase } j] = 1 - \frac{\boldsymbol\alpha\, e^{\mathbf{Q}s}(-\mathbf{Q})^{-1}\mathbf{e}_j}{\boldsymbol\alpha(-\mathbf{Q})^{-1}\mathbf{e}_j}, \qquad s \ge 0,
$$

independently of the birth rate (the age of a customer in an $M/PH/\infty$ queue in steady state).

## Expansion

The probability of being in phase $j$ at age $s$ is $\boldsymbol\alpha e^{\mathbf{Q}s}\mathbf{e}_j$. For Poisson births the density of the age of an individual found in phase $j$ is proportional to this, and integrating gives $F_j$.

## Sources

- Sophie Hautphenne, Melanie Massaro, Peter Taylor, "How old is this bird? The age distribution under some phase sampling schemes", arXiv (2015); Journal of Mathematical Biology (2017). Section 3, Lemma 3.1. <https://doi.org/10.48550/arXiv.1504.03527>. Published version: Journal of Mathematical Biology 75(6-7) (2017), 1319–1347, <https://doi.org/10.1007/s00285-017-1121-x>; locators above refer to the arXiv version.
