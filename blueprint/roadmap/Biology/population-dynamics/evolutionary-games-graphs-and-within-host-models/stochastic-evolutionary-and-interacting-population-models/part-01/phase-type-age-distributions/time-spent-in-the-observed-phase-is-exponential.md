# Time spent in the observed phase is exponential

One individual with a phase-type lifetime is observed at the first event of an independent Poisson process and found in a given phase. This page asks how long the individual has already been in that phase at the observation, given the observed phase.

Model an individual's life as a continuous-time Markov chain on transient phases $\{1,\dots,m\}$ and one absorbing state $0$ (death). Let $\mathbf{Q}$ be the $m \times m$ sub-generator on the transient phases, $\boldsymbol\alpha$ the initial phase distribution at birth, and $\lambda_j = -Q_{jj}$ the rate of leaving phase $j$. Follow the individual from birth and observe its phase at the first event of an independent Poisson process of rate $\gamma > 0$. $A_o$ is the individual's age at this observation and $\varphi_o$ its phase then, given that it is alive.

Write $A_o = Y_j + Z_j$, where $Z_j$ is the time already spent in phase $j$ at the observation and $Y_j = A_o - Z_j$ is the age at which the individual last entered phase $j$.

**Proposition.** Given $\varphi_o = j$, $Z_j$ is exponential with rate $\gamma + \lambda_j$.

## Expansion

The exponential law of $Z_j$ comes from the race, started at the last entry into phase $j$, between leaving phase $j$ (rate $\lambda_j$) and the observation (rate $\gamma$): the joint density of $(Y_j, Z_j)$ factorizes, with factor $e^{-(\lambda_j+\gamma)z}$ in $Z_j$.

## Sources

- Sophie Hautphenne, Melanie Massaro, Peter Taylor, "How old is this bird? The age distribution under some phase sampling schemes", arXiv (2015); Journal of Mathematical Biology (2017). Section 4.1, Proposition 4.3. <https://doi.org/10.48550/arXiv.1504.03527>. Published version: Journal of Mathematical Biology 75(6-7) (2017), 1319–1347, <https://doi.org/10.1007/s00285-017-1121-x>; locators above refer to the arXiv version.
