# Age at the last of k Poisson observations

One individual with a phase-type lifetime is observed several times, at the events of an independent Poisson process, and its phase is recorded each time. This page asks what the distribution of its age at the last observation is, given the sequence of observed phases.

Model an individual's life as a continuous-time Markov chain on transient phases $\{1,\dots,m\}$ and one absorbing state $0$ (death). Let $\mathbf{Q}$ be the $m \times m$ sub-generator on the transient phases, $\boldsymbol\alpha$ the initial phase distribution at birth, and $\mathbf{I}$ the $m \times m$ identity matrix. The lifetime $L$ is phase-type $\mathrm{PH}(\boldsymbol\alpha,\mathbf{Q})$. Follow the individual from birth and observe its phase at each of the first $k \ge 2$ events of an independent Poisson process of rate $\gamma > 0$, conditional on the individual being alive at the $k$-th one. The observed phase sequence is $(j_1,\dots,j_k)$, the phases seen at the successive observations. As for a single observation, the formulas are built from $\mathbf{T} = \mathbf{Q} - \gamma\mathbf{I}$.

**Proposition.** Successive observations at Poisson epochs give analogous block-matrix-exponential formulas for the age at the $k$-th observation given the observed phase sequence.

## Sources

- Sophie Hautphenne, Melanie Massaro, Peter Taylor, "How old is this bird? The age distribution under some phase sampling schemes", arXiv (2015); Journal of Mathematical Biology (2017). Section 4.2, Proposition 4.5. <https://doi.org/10.48550/arXiv.1504.03527>. Published version: Journal of Mathematical Biology 75(6-7) (2017), 1319–1347, <https://doi.org/10.1007/s00285-017-1121-x>; locators above refer to the arXiv version.
