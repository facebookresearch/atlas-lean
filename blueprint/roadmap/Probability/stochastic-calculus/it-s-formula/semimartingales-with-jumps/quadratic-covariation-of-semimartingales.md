# Quadratic covariation of semimartingales

For [semimartingales](semimartingale.md) $X$ and $Y$, the covariation is

$$[X, Y] = XY - X_0 Y_0 - \int X_-\, dY - \int Y_-\, dX,$$

with the [stochastic integrals](stochastic-integral-against-a-semimartingale.md) of the left limits, and $[X] = [X, X]$ is the quadratic variation of $X$. For partitions $(\pi_n)$ of $[0, \infty)$ with mesh tending to $0$,

$$[X, Y]_t = \lim_{n \to \infty} \sum_{s \in \pi_n,\ s < t} (X_{s' \wedge t} - X_s)(Y_{s' \wedge t} - Y_s),$$

in probability uniformly for $t$ in bounded intervals, where $s'$ is the next point of $\pi_n$. Almost surely, $[X]$ is nondecreasing, $[X, Y]$ has finite variation and $\Delta [X, Y] = \Delta X\, \Delta Y$. The decomposition

$$[X, Y]_t = [X, Y]^c_t + \sum_{s \le t} \Delta X_s\, \Delta Y_s$$

into a continuous part $[X, Y]^c$ and a pure jump part defines the continuous part of the covariation; $[X]^c = [X, X]^c$.

## Depends on

- [Semimartingale](semimartingale.md): $X$ and $Y$.
- [Stochastic integral against a semimartingale](stochastic-integral-against-a-semimartingale.md): $\int X_-\, dY$ and $\int Y_-\, dX$.

## Proof depends on

No proof is written here yet.

## Sources

- A. Eberle, *Stochastic Analysis*, lecture notes, University of Bonn, version of November 1, 2019, <https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf>, Section 6.3, Definition 6.18, Corollary 6.19 and the decomposition (6.38).
