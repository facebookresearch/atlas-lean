# The two-player game of Escape

In the positive-word scope used in §6, let $Q_0$ be a nonempty finite target language and let $\mathcal Q$ be a set of finite view languages, all contained in $\Sigma^+$ for the same alphabet $\Sigma$. The game $\mathrm{Escape}(Q_0,\mathcal Q)$ is played by Fugitive and Crocodile on red–green graphs with distinguished endpoints $a,b$.

- Fugitive chooses $w\in Q_0$. The initial graph $D_0$ is the green canonical path for $w$ from $a$ to $b$.
- From $D_\beta$, Crocodile selects a request for a constraint in $\mathcal Q^{\leftrightarrow}$. Fugitive chooses how to answer it by adding a path; the enlarged graph is $D_{\beta+1}$.
- At a limit ordinal $\lambda$, the position is the union of the earlier graphs. If there is no request, the position remains unchanged for the rest of the play.

At the final position $D_{\omega^2}$, Fugitive loses if there is a red $Q_0$-path from $a$ to $b$, and wins otherwise.

## Depends on

- [Regular path queries and finite path languages](path-queries.md)
- [Red and green copies of a path query](red-green-requests.md)

## Proof depends on

None.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, §4.2, rules of Escape, p. 15:7; §6, pp. 15:9–15:10, for the positive-word application.
