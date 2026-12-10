# Equivalence of competing exponential exits

This page concerns a state X that an individual leaves at the first of several independent exponential event times, where the event that occurs first decides the next state. It asks how the mean-field model of such a state compares with a model that has one exponential dwell time.

**Setting.** Let $T_1, \dots, T_n$ be independent random times, where $T_i \sim \mathrm{Exp}(r_i)$ is exponential with rate $r_i > 0$. An individual leaves X at the time $T = \min_i T_i$ of the first event. On leaving, it enters one of the states $Y_1, \dots, Y_m$. Here $p_{i\ell}$ is the probability that an individual leaving X because $T = T_i$ enters $Y_\ell$, and $p_\ell$ is the probability that an individual leaving X enters $Y_\ell$. Sums over $i$ run over $i = 1, \dots, n$.

**Theorem.** If the dwell time in X is $T = \min_i T_i$ with independent $T_i \sim \mathrm{Exp}(r_i)$, and an individual exiting because $T = T_i$ moves to state $Y_\ell$ with probability $p_{i\ell}$, the mean-field model is the same as one with dwell time $\mathrm{Exp}(r)$, $r = \sum_i r_i$, and exit probabilities $p_\ell = \sum_i p_{i\ell} r_i / r$.

## Sources

- Paul J. Hurtado and Cameron Richards, "Finding Reproduction Numbers for Epidemic Models and Predator-Prey Models of Arbitrary Finite Dimension Using the Generalized Linear Chain Trick", *Bulletin of Mathematical Biology* 87 (2025), 89, <https://doi.org/10.1007/s11538-025-01467-5>. Preprint version: arXiv:2008.06768 (2020), Theorem 2 (Mean field equivalence of proportional outputs & competing exponential event times), Section 2.2, <https://doi.org/10.48550/arXiv.2008.06768>.
