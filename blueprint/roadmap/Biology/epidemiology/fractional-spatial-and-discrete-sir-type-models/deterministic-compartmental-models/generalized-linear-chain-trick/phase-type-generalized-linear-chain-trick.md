# Phase-type generalized linear chain trick

This page concerns a state X of a compartmental model in which the time each individual spends is phase-type distributed. It answers which mean-field ordinary differential equations govern the amounts in the sub-states of X, and what the outflows from X are.

**Phase-type distributions.** A continuous phase-type distribution with parameters $(\boldsymbol\alpha, \mathbf A)$ is the law of the absorption time of a continuous-time Markov chain with $k$ transient states and one absorbing state, started from the distribution $\boldsymbol\alpha \in [0,1]^k$ on the transient states (with $\alpha_* = 1 - \mathbf 1^{\mathsf T}\boldsymbol\alpha$ the probability of starting absorbed). Here $\mathbf A$ is the $k\times k$ transient block of the rate matrix: off-diagonal entries are non-negative, diagonal entries are minus the total exit rates, and $\mathbf a = -\mathbf A\mathbf 1$ is the vector of absorption rates. Here $\mathbf 1$ is the column vector of ones of length $k$, and ${}^{\mathsf T}$ denotes the transpose. The sub-state $X_i$ below corresponds to the $i$-th transient state of the chain, and $x_i(t)$ is the amount of individuals in $X_i$ at time $t$. The Hadamard product $\circ$ of two vectors is their element-wise product.

**Theorem (GLCT).** Suppose individuals enter a state X at rate $\mathcal I(t)$ and the time spent in X is phase-type with parameters $(\boldsymbol\alpha, \mathbf A)$. Partition X into sub-states $X_1, \dots, X_k$ with amounts $\mathbf x(t) = (x_1, \dots, x_k)^{\mathsf T}$. Then the mean-field equations are

$$\frac{d\mathbf x}{dt} = \boldsymbol\alpha\, \mathcal I(t) + \mathbf A^{\mathsf T}\mathbf x(t),$$

the outflow from the sub-states is $(-\mathbf A\mathbf 1) \circ \mathbf x$ (Hadamard product), and the total outflow from X is $(-\mathbf A\mathbf 1)^{\mathsf T}\mathbf x$.

## Proof sketch

The mean-field amount in sub-state $j$ at time $t$ is the integral over past entry times $s$ of $\mathcal I(s)$ times the probability that an individual entering at $s$ is in phase $j$ at time $t$, namely $(\boldsymbol\alpha^{\mathsf T} e^{\mathbf A(t-s)})_j$, where $e^{\mathbf A t}$ is the matrix exponential. Differentiating this convolution gives the linear ODE with input $\boldsymbol\alpha\,\mathcal I(t)$ and matrix $\mathbf A^{\mathsf T}$. Writing compartmental models in this matrix-vector form lets threshold quantities be computed for arbitrary numbers of sub-states at once.

## Sources

- Paul J. Hurtado and Cameron Richards, "Finding Reproduction Numbers for Epidemic Models and Predator-Prey Models of Arbitrary Finite Dimension Using the Generalized Linear Chain Trick", *Bulletin of Mathematical Biology* 87 (2025), 89, <https://doi.org/10.1007/s11538-025-01467-5>. Preprint version: arXiv:2008.06768 (2020), Theorem 1 (GLCT for Phase-Type Distributions), Section 2.2, <https://doi.org/10.48550/arXiv.2008.06768>.
