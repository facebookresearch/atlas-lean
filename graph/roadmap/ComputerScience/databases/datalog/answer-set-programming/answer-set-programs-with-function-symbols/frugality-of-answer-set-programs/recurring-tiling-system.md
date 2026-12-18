# Recurring solutions of a tiling system

A *tiling system* is a tuple $\mathfrak{T} = \langle T, \mathit{HI}, \mathit{VI}, t_0 \rangle$ consisting of a finite set $T$ of tiles, subsets $\mathit{HI}, \mathit{VI} \subseteq T \times T$ of horizontally and vertically incompatible ordered pairs of tiles, and a distinguished tile $t_0 \in T$ (so $T$ is nonempty).

A *recurring solution* of $\mathfrak{T}$ is a function $f \colon \mathbb{N} \times \mathbb{N} \to T$ satisfying both of the following conditions:

1. For all $i, j \in \mathbb{N}$, $\langle f(i, j), f(i + 1, j) \rangle \notin \mathit{HI}$ and $\langle f(i, j), f(i, j + 1) \rangle \notin \mathit{VI}$.
2. There is an infinite subset $S \subseteq \mathbb{N}$ such that $f(0, j) = t_0$ for every $j \in S$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, "Finite Groundings for ASP with Functions: A Journey through Consistency", in *Proceedings of the Thirty-Third International Joint Conference on Artificial Intelligence (IJCAI-24)*, 2024, pp. 3386–3394, <https://doi.org/10.24963/ijcai.2024/375>: Section 3.2, Definition 2, p. 3388 (identical numbering in arXiv:2405.15794v1, <https://arxiv.org/abs/2405.15794v1>, p. 3).
