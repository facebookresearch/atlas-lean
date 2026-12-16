# Residency computation for interacting trajectories

For the births
$(t_1, a_1), \ldots, (t_n, a_n)$, start from the half-line array holding $(0, 0, 0, 1)$ (start time,
parent, slope, height at the start) and the residency array holding $(0, 0)$ (start time, type), and
process the births in order. For the birth $(t_i, a_i)$: move a pointer forward, from where it was,
as long as the next residency starts at or before $t_i$, one unit per move; with $(s_j, m_j)$ the
residency reached and $P$ the half-line $m_j$, append the half-line
$(t_i, m_j, b_P + a_i, y_P + b_P (t_i - t_P) - 1)$; then, while the residency array is nonempty and
the new half-line $M$ is steeper than the half-line $L$ of its last residency $(s, m)$: if the lines
through $L$ and $M$ meet at a time $x < s$, remove that residency, one unit per removal, and
otherwise append the residency $(x, i)$ and stop. One unit is also charged per birth, and nothing
else is counted. The result is the residency array and the half-line array.

## Sources

- introduced here, for Algorithm 1 of Friedl, Nemkin and Tóbiás (Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Section 4.2, Algorithm 1; numbering of arXiv:2502.11561v4 (the version read)), which is stated there as pseudocode for a nondegenerate ordered input, without a cost model.
