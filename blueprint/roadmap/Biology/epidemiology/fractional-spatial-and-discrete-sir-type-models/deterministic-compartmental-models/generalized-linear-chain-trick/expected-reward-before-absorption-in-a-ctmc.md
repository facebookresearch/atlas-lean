# Expected reward before absorption in a CTMC

This page concerns an absorbing continuous-time Markov chain in which each transient state earns a reward at a fixed rate while the chain stays in it. It asks for the expected total reward that the chain earns before it is absorbed.

**Setting.** Consider a continuous-time Markov chain with $k$ transient states and one absorbing state, started from the distribution $\boldsymbol\alpha \in [0,1]^k$ on the transient states. Here $\mathbf A$ is the $k\times k$ transient block of the rate matrix: off-diagonal entries are non-negative, and diagonal entries are minus the total exit rates. $\mathbf A^{-1}$ is its inverse. The absorption time of the chain is phase-type with parameters $(\boldsymbol\alpha, \mathbf A)$, and it is the dwell time. If the chain spends a total time $T_i$ in transient state $i$, and that state has reward rate $g_i$, the reward accrued there is $g_i T_i$. The vector $\mathbf g = (g_1, \dots, g_k)^{\mathsf T}$ holds the reward rates, $\mathbf 1$ is the column vector of ones, and ${}^{\mathsf T}$ denotes the transpose.

**Theorem.** If time in transient state $i$ accrues reward at rate $g_i$, the expected total reward before absorption is $\boldsymbol\alpha^{\mathsf T}(-\mathbf A^{-1})\mathbf g$; with $\mathbf g = \mathbf 1$ this is the mean dwell time.

## Proof sketch

The reward formula holds because $-\mathbf A^{-1}$ is the Green matrix whose $(i,j)$ entry is the expected time spent in $j$ starting from $i$.

## Sources

- Paul J. Hurtado and Cameron Richards, "Finding Reproduction Numbers for Epidemic Models and Predator-Prey Models of Arbitrary Finite Dimension Using the Generalized Linear Chain Trick", *Bulletin of Mathematical Biology* 87 (2025), 89, <https://doi.org/10.1007/s11538-025-01467-5>. Preprint version: arXiv:2008.06768 (2020), Theorem 5 (appendix on expected rewards), <https://doi.org/10.48550/arXiv.2008.06768>.
