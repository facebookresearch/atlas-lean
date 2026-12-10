# Linear chain trick for hypoexponential times

This page concerns a state X of a compartmental model in which the time each individual spends is a sum of independent exponential stages. It gives the mean-field equations for the amounts in the stages, which is the classical linear chain trick.

**Setting.** Individuals enter a state X at rate $\mathcal I(t)$. X is partitioned into sub-states $X_1, \dots, X_k$, where $x_i(t)$ is the amount of individuals in $X_i$ at time $t$ and $\dot x_i = dx_i/dt$. A hypoexponential (generalized Erlang) dwell time with rates $r_1, \dots, r_k$ is the sum of $k$ independent exponential times with rates $r_i$. When all $r_i = r$, it is the Erlang distribution with rate $r$ and shape $k$, and its mean is $\tau = k/r$.

**Corollary (linear chain trick).** If the dwell time is hypoexponential with rates $r_1, \dots, r_k > 0$ (Erlang with rate $r = k/\tau$ and mean $\tau$ when all $r_i = r$), then

$$\dot x_1 = \mathcal I(t) - r_1 x_1, \qquad \dot x_i = r_{i-1}x_{i-1} - r_i x_i, \quad i = 2, \dots, k.$$

## Proof sketch

The chain is the special case of the [Phase-type generalized linear chain trick](phase-type-generalized-linear-chain-trick.md), $d\mathbf x/dt = \boldsymbol\alpha\,\mathcal I(t) + \mathbf A^{\mathsf T}\mathbf x$. It uses $\boldsymbol\alpha = \mathbf e_1$, the first standard basis vector, and the bidiagonal $\mathbf A$ with diagonal $-r_1, \dots, -r_k$ and superdiagonal $r_1, \dots, r_{k-1}$, which is the phase-type form of the hypoexponential law.

## Sources

- Paul J. Hurtado and Cameron Richards, "Finding Reproduction Numbers for Epidemic Models and Predator-Prey Models of Arbitrary Finite Dimension Using the Generalized Linear Chain Trick", *Bulletin of Mathematical Biology* 87 (2025), 89, <https://doi.org/10.1007/s11538-025-01467-5>. Preprint version: arXiv:2008.06768 (2020), Corollary 1 (Linear Chain Trick for Erlang and Hypoexponential Distributions), Section 2.2, <https://doi.org/10.48550/arXiv.2008.06768>.
