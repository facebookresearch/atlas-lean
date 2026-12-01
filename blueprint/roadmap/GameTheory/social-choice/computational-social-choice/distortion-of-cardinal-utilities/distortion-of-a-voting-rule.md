# Distortion of a voting rule

Fix voters $N = \{1, \dots, n\}$ and candidates $C = \{1, \dots, m\}$. A *cardinal profile* assigns to each voter $i$ utilities $u^i_j \in \{0, 1, 2, \dots\}$ for $j \in C$; write $u_j = \sum_i u^i_j$ for the total utility of $j$. A profile of strict rankings $\succ = (\succ_1, \dots, \succ_n)$ is *derived from* $u$ if $u^i_{j_1} > u^i_{j_2}$ implies $j_1 \succ_i j_2$ for all $i, j_1, j_2$ (equal utilities may be ranked either way). A *voting rule* $F$ maps ranking profiles to candidates. A *positional scoring rule* with scores $\alpha_1 \ge \alpha_2 \ge \dots \ge \alpha_m$ gives a candidate $\alpha_l$ points from each voter who ranks it in position $l$ and elects a candidate of maximal total score; Borda uses $\alpha_l = m - l$ and veto uses $\alpha_1 = \dots = \alpha_{m-1} = 1$, $\alpha_m = 0$.

The *distortion* $\Delta^n_m(F)$ is the supremum of $\max_j u_j / u_{F(\succ)}$ over all cardinal profiles $u$ in which every voter's utilities have the same sum $K \ge 1$ and all ranking profiles $\succ$ derived from $u$, where ties in the election are broken in favour of a candidate of least total utility, and a ratio with zero denominator and positive numerator counts as $\infty$. $F$ has *unbounded distortion* if for some $m$ and every $k$, $\Delta^n_m(F) > k$ for infinitely many $n$.

## Depends on

None.

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331, <https://doi.org/10.1007/11839354_23>. Sections 2 and 3 (scoring protocols, Definitions 1–3).
