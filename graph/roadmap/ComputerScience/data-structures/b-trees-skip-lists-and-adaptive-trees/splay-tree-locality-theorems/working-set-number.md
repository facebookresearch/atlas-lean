# Working-set number

Let $x_1, \dots, x_m$ be a list of accesses to keys with decidable equality. At a position $1 \le j \le m$, the working-set number $t(j)$ is the number of distinct keys in the window ending at $x_j$, which is included. The window starts immediately after the last previous occurrence of $x_j$, or at the start of the list if there is no previous occurrence. For an immediate repeat, $t(j)=1$. An empty list has no valid position.

## Sources

- D. D. Sleator and R. E. Tarjan, "Self-Adjusting Binary Search Trees", Journal of the ACM 32(3), 1985.
