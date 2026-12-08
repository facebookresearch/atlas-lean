# Point mass at zero of the phase entry age

One individual with a phase-type lifetime is observed at the first event of an independent Poisson process and found in a given phase. This page asks how probable it is that the individual was born in that phase and stayed in it until the observation, given the observed phase.

Model an individual's life as a continuous-time Markov chain on transient phases $\{1,\dots,m\}$ and one absorbing state $0$ (death). Let $\mathbf{Q}$ be the $m \times m$ sub-generator on the transient phases (nonsingular), $\boldsymbol\alpha$ the initial phase distribution at birth (a $1 \times m$ row vector), $\alpha_j$ its $j$-th entry (the probability of being born in phase $j$), $\mathbf{e}_j$ the $j$-th unit column vector, $\mathbf{I}$ the $m \times m$ identity matrix, and $\lambda_j = -Q_{jj}$. Follow the individual from birth and observe its phase at the first event of an independent Poisson process of rate $\gamma > 0$. $A_o$ is the individual's age at this observation and $\varphi_o$ its phase then, given that it is alive. Let $\mathbf{T} = \mathbf{Q} - \gamma\mathbf{I}$.

Write $A_o = Y_j + Z_j$, where $Z_j$ is the time already spent in phase $j$ at the observation and $Y_j = A_o - Z_j$ is the age at which the individual last entered phase $j$.

**Proposition.** Given $\varphi_o = j$, $Y_j$ has an atom at $0$ (born in phase $j$ and never left it) of mass $\alpha_j / \big((\lambda_j+\gamma)\,\boldsymbol\alpha(-\mathbf{T})^{-1}\mathbf{e}_j\big)$.

## Sources

- Sophie Hautphenne, Melanie Massaro, Peter Taylor, "How old is this bird? The age distribution under some phase sampling schemes", arXiv (2015); Journal of Mathematical Biology (2017). Section 4.1, Proposition 4.2. <https://doi.org/10.48550/arXiv.1504.03527>. Published version: Journal of Mathematical Biology 75(6-7) (2017), 1319–1347, <https://doi.org/10.1007/s00285-017-1121-x>; locators above refer to the arXiv version.
