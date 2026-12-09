# Barrier strategies are admissible

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) for a spectrally negative Lévy process $X$, the barrier strategy $\pi_a$ at every level $a \ge 0$ is an admissible dividend strategy, for every starting point $x \ge 0$.

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): strategies, admissibility and the barrier strategy $L^a_t = (\sup_{0 \le s < t} X_s - a) \vee 0$ for $t > 0$, $L^a_0 = 0$.

## Proof depends on

- [Spectrally negative Lévy processes have no upward jumps](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-processes-have-no-upward-jumps.md): almost surely $X_t \le X_{t-}$ for every $t > 0$.
- [Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/levy-process.md): paths are right-continuous with left limits and $X$ is adapted. Write $S_t = \sup_{0 \le s < t} X_s$ for $t > 0$. It is a strategy: $L^a_0 = 0$; $S$ is nondecreasing, so $L^a$ is; $S$ is left-continuous as a supremum over $[0, t)$, so $L^a$ is left-continuous on $(0, \infty)$, and at $0$ it is left-continuous trivially; and by right-continuity of the paths $S_t$ equals the supremum over rational $s < t$ together with $s = 0$, so it is $\mathcal F_t$-measurable. Admissibility at $t > 0$: $\sup_{0 \le s \le t} X_s = \max(S_t, X_t)$ and $X_t \le X_{t-} \le S_t$, so $S_{t+} = S_t$, $L^a_{t+} = L^a_t$, and $L^a_{t+} - L^a_t = 0 \le U^a_t$ for $0 < t < \sigma^{\pi_a}$. At $t = 0$: $S_{0+} = X_0 = x$ by right-continuity, so $L^a_{0+} - L^a_0 = (x - a) \vee 0 \le x = U^a_0$, because $a \ge 0$ and $x \ge 0$.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 2 (the definitions of a dividend strategy, of admissibility, $L^\pi_{t+} - L^\pi_t \le U^\pi_t$ for $t < \sigma^\pi$, and of $\pi_a$, with "Note that $\pi_a \in \Pi$").
- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 1 (a spectrally negative Lévy process has no positive jumps), used at $t > 0$.
