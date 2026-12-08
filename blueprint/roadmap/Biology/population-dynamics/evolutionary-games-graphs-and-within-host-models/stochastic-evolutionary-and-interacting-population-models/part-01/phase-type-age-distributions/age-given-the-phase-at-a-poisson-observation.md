# Age given the phase at a Poisson observation

One individual with a phase-type lifetime is followed from birth, and its phase is observed at the first event of an independent Poisson process. No assumption is made on the birth process. This page asks what the distribution of its age at that observation is, given the observed phase.

Model an individual's life as a continuous-time Markov chain on transient phases $\{1,\dots,m\}$ and one absorbing state $0$ (death). Let $\mathbf{Q}$ be the $m \times m$ sub-generator on the transient phases (nonsingular), $\boldsymbol\alpha$ the initial phase distribution at birth (a $1 \times m$ row vector), $\mathbf{e}_j$ the $j$-th unit column vector, and $\mathbf{I}$ the $m \times m$ identity matrix. The lifetime $L$ is phase-type $\mathrm{PH}(\boldsymbol\alpha,\mathbf{Q})$. Observations occur at the events of a Poisson process of rate $\gamma > 0$, independent of the phase process. $A_o$ is the individual's age at the first observation, and $\varphi_o$ is its phase then. $e^{\mathbf{T}s}$ is the matrix exponential of $\mathbf{T}s$.

**Proposition (Poisson observation).** Follow one individual from birth and observe its phase at the first event $A_o$ of an independent Poisson process of rate $\gamma$, conditional on the individual being alive then, in phase $\varphi_o = j$. With $\mathbf{T} = \mathbf{Q} - \gamma\mathbf{I}$,

$$
\mathbb{P}[A_o \le s \mid \varphi_o = j] = 1 - \frac{\boldsymbol\alpha\, e^{\mathbf{T}s}(-\mathbf{T})^{-1}\mathbf{e}_j}{\boldsymbol\alpha(-\mathbf{T})^{-1}\mathbf{e}_j}, \qquad s \ge 0 .
$$

## Expansion

The probability of being in phase $j$ at age $s$ is $\boldsymbol\alpha e^{\mathbf{Q}s}\mathbf{e}_j$. Under Poisson observation, the observation happens at age $s$ with density $\gamma e^{-\gamma s}$, so the joint density of age $s$ and phase $j$ is $\gamma\,\boldsymbol\alpha e^{(\mathbf{Q}-\gamma\mathbf{I})s}\mathbf{e}_j$; normalizing over $s$ gives the formula with $\mathbf{T}$.

## Sources

- Sophie Hautphenne, Melanie Massaro, Peter Taylor, "How old is this bird? The age distribution under some phase sampling schemes", arXiv (2015); Journal of Mathematical Biology (2017). Section 4.1, Proposition 4.1. <https://doi.org/10.48550/arXiv.1504.03527>. Published version: Journal of Mathematical Biology 75(6-7) (2017), 1319–1347, <https://doi.org/10.1007/s00285-017-1121-x>; locators above refer to the arXiv version.
