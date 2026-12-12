# Sum of state overlaps on an adversary relation

Let $f:\{0,1\}^N\to\{0,1\}$ for $N\ge 1$, and let $R\subseteq f^{-1}(0)\times f^{-1}(1)$. Consider a quantum algorithm that starts in a fixed basis state and alternates input-independent unitaries $U_0,\ldots,U_T$ with $T$ bit queries. For $0\le t\le T$, write $\psi_x^t$ for its unit state vector just after $U_t$ on input $x$; in particular $U_0$ precedes the first query. The overlap sum at time $t$ is

$$
S_t=\sum_{(x,y)\in R}\bigl|\langle\psi_x^t,\psi_y^t\rangle\bigr|.
$$

Each ordered pair contributes the magnitude of its inner product, not its square.

## Depends on

- [Query algorithm](../query-algorithm.md)
- [Bit oracle](../bit-oracle.md)
- [State after $t$ queries](../query-state.md)

## Proof depends on

None.

## Sources

- R. de Wolf, [*Quantum Computing: Lecture Notes*](https://arxiv.org/pdf/1907.09415v6), §11.3, p. 93, definition of $S_t$.
