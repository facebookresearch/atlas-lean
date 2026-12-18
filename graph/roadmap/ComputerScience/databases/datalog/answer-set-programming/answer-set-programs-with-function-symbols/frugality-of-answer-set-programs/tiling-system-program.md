# The normal answer set program encoding a tiling system

Let $\mathfrak{T} = \langle T, \mathit{HI}, \mathit{VI}, t_0 \rangle$ be a finite [tiling system](recurring-tiling-system.md). Fix a first-order signature containing a constant (nullary function symbol) $c_0$, a unary function symbol $s$, mutually distinct unary predicates $\mathit{Dom}$ and $\mathit{Below}_{t_0}$, a distinct binary predicate $\mathit{Tile}_t$ for each $t \in T$, and distinct variables $X$ and $Y$.

The encoding program $P_{\mathfrak{T}}$ is the finite [safe normal program](../../../safe-normal-program.md) consisting of the ground fact $\mathit{Dom}(c_0)$ together with the following rules:

$$
\begin{aligned}
\mathit{Dom}(s(X)) &\leftarrow \mathit{Dom}(X), \\
\mathit{Tile}_t(X, Y) &\leftarrow \mathit{Dom}(X),\, \mathit{Dom}(Y),\, \{\neg \mathit{Tile}_{t'}(X, Y) \mid t' \in T \setminus \{t\}\} && \text{for each } t \in T, \\
&\leftarrow \mathit{Tile}_t(X, Y),\, \mathit{Tile}_{t'}(s(X), Y) && \text{for each } \langle t, t' \rangle \in \mathit{HI}, \\
&\leftarrow \mathit{Tile}_t(X, Y),\, \mathit{Tile}_{t'}(X, s(Y)) && \text{for each } \langle t, t' \rangle \in \mathit{VI}, \\
\mathit{Below}_{t_0}(Y) &\leftarrow \mathit{Tile}_{t_0}(c_0, s(Y)), \\
\mathit{Below}_{t_0}(Y) &\leftarrow \mathit{Below}_{t_0}(s(Y)), \\
&\leftarrow \mathit{Dom}(Y),\, \neg \mathit{Below}_{t_0}(Y).
\end{aligned}
$$

Here $\{\neg \mathit{Tile}_{t'}(X, Y) \mid t' \in T \setminus \{t\}\}$ denotes the finite set of negative body literals $\neg \mathit{Tile}_{t'}(X, Y)$ over all $t' \in T \setminus \{t\}$, which is empty when $|T| = 1$.

## Depends on

- [Recurring solutions of a tiling system](recurring-tiling-system.md)
- [Safe normal program](../../../safe-normal-program.md)

## Proof depends on

None.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, "Finite Groundings for ASP with Functions: A Journey through Consistency", in *Proceedings of the Thirty-Third International Joint Conference on Artificial Intelligence (IJCAI-24)*, 2024, pp. 3386–3394, <https://doi.org/10.24963/ijcai.2024/375>: Section 3.2, Definition 3, rules (3)–(9), p. 3388 (identical numbering in arXiv:2405.15794v1, <https://arxiv.org/abs/2405.15794v1>, p. 3).
