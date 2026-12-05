# An open-set hitting time need not stop

A continuous process adapted to its natural filtration can have an open-set hitting time which is not a [stopping time](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md). Take the two-point probability space $\Omega=\{-1,1\}$ with its full sigma-algebra and both outcomes of positive probability. Let $\xi(\omega)=\omega$, $X_t=t\xi$ for $t\ge0$, $\mathcal F_t=\sigma(X_s:0\le s\le t)$, and $O=(0,\infty)$. Write $\tau_O=\inf\{t\ge0:X_t\in O\}$ with $\inf\varnothing=+\infty$.

The natural filtration is trivial at $0$ because $X_0=0$. At each $t>0$ it is the full sigma-algebra, since $X_t/t=\xi$. Thus it is not right-continuous at $0$. On $\{\xi=1\}$ all strictly positive times are hits, so their infimum is $0$ even though $X_0\notin O$. On $\{\xi=-1\}$ there is no hit, and $\tau_O=+\infty$. Consequently

$$\{\tau_O\le0\}=\{\xi=1\}\notin\mathcal F_0.$$

The strict events still have the required measurability: $\{\tau_O<0\}=\varnothing$, and for each finite $t>0$, $\{\tau_O<t\}=\{\xi=1\}\in\mathcal F_t$. The failure is in passing from strict to non-strict events at $0$.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Sources

- Stanford University, STATS 310C, [Lecture 6](https://web.stanford.edu/class/stats310c/NOTES/Stat310C-Lect6.pdf), p. 1, example with $X_t(\omega)=\omega t$ and $O=(0,\infty)$; it takes the two signs equally likely, and the same argument works whenever both have positive probability.
- Klaus Ritter, [*Stochastic Differential Equations*](https://math.rptu.de/fileadmin/AG_Computational_Stochastics/Files_of_Lectures/sde_2019.pdf), Kaiserslautern, winter semester 2018/19, §II.1, Theorems 5 and 9(i), pp. 22–23, for the role of right-continuity of the filtration.
